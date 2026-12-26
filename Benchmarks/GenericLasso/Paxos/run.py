"""Run native Lasso Tarjan and the SCC engine on the same streaming Paxos product."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SCC = HERE.parents[2] / "Veil/Core/Tools/LivenessMC/Assembly/SCC"
MODEL = HERE.parents[1] / "GenericLace/paxos_model.c"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SCC))
from callback import FLAGS, build_engine, run_recovery_test

# Independent regression counts for the underlying model, excluding any
# stuttering transitions added to totalize deadlocks (see Benchmarks/Paxos).
COUNTS = {1: (105, 373), 2: (6801, 30618), 3: (362361, 1858215)}


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def build_lean(work):
    # Reuse the native dependency builder from the other Lasso benchmarks.
    sys.path.insert(0, str(HERE.parent))
    from Compare.run import dependencies

    paths = os.environ.get("LEAN_PATH") or output("lake", "env", "printenv", "LEAN_PATH")
    env = dict(os.environ, LEAN_PATH=paths, PAXOS_IMPORTS=str(work / "imports.json"))
    c = work / "LeanTarjan.c"
    subprocess.run(["lean", "-R", HERE, "-c", c, HERE / "LeanTarjan.lean"], env=env, check=True)
    with ThreadPoolExecutor(2) as pool:
        deps = dependencies(work, paths, set(), pool)
    include = Path(output("lean", "--print-prefix")) / "include"
    obj = work / "Bench.o"
    subprocess.run(["clang", *FLAGS, "-DLEAN_BASELINE", "-I", include, "-c",
                    HERE / "Bench.c", "-o", obj], check=True)
    exe = work / "LeanTarjan"
    subprocess.run(["leanc", "-O3", "-DNDEBUG", c, obj, work / "model.o",
                    *deps, "-o", exe], check=True)
    return exe


def build_validator(work, arch):
    """Run the same assembly and then the compiled Lean stream checker."""
    env = dict(os.environ, LEAN_PATH=str(work))
    for folder, name in [(SCC, "SccStream"), (SCC, "SccWalk"), (HERE, "ValidateStream")]:
        subprocess.run(["lean", "-R", folder, "-o", work / f"{name}.olean",
                        "-c", work / f"{name}.c", folder / f"{name}.lean"], env=env, check=True)
    include = Path(output("lean", "--print-prefix")) / "include"
    obj = work / "CheckBench.o"
    subprocess.run(["clang", *FLAGS, "-DLEAN_VALIDATOR", "-I", include, "-c",
                    HERE / "Bench.c", "-o", obj], check=True)
    exe = work / arch
    subprocess.run(["leanc", "-O3", "-DNDEBUG", work / "ValidateStream.c", work / "SccStream.c",
                    work / "SccWalk.c",
                    obj, work / "model.o", work / f"{arch}.s", "-o", exe], check=True)
    return exe


def measure(cmd, n, votes, samples):
    raw = output(*cmd, str(n), str(int(votes)), str(samples))
    rows = list(map(json.loads, raw.splitlines()))
    if len(rows) != samples:
        raise ValueError(f"{cmd} returned {len(rows)} samples, expected {samples}")
    states, edges = COUNTS[n]
    for r in rows:
        if r["holds"] == votes or (r["witness_vertices"] > 1) != votes:
            raise ValueError(f"Incorrect verdict from {cmd} on {n} ballots, votes={votes}: {r}")
        if not votes and (r["explored"], r["rows"], r["edges"] - r["stutters"]) != (states, states, edges):
            raise ValueError(f"Incorrect exploration counts from {cmd} on {n} ballots: {r}")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=5, help="timed runs after one warm-up")
    parser.add_argument("--cpu", type=int, help="pin all timed processes to this CPU")
    parser.add_argument("--skip-lean", action="store_true", help="run only the assembly benchmarks")
    parser.add_argument("--arm-sysroot", type=Path, help="also check static AArch64 binaries under QEMU")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.arm_sysroot and native == "Arm64":
        parser.error("AArch64 already runs natively on this machine")

    parent = Path(".lake/temporal-asm/sccpaxos").resolve()
    parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
    run_recovery_test(work)
    subprocess.run(["clang", *FLAGS, "-c", MODEL, "-o", work / "model.o"], check=True)
    commands = {native: [build_engine(work, native, [HERE / "Bench.c", work / "model.o"], "paxos_edge")]}
    if not args.skip_lean:
        commands[native] = [build_validator(work, native)]
        commands["Lean"] = [build_lean(work)]
    if args.arm_sysroot:
        arm = build_engine(work, "Arm64", [HERE / "Bench.c", MODEL], "paxos_edge", args.arm_sysroot)
        commands["QEMU"] = [args.qemu, arm]
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})

    report = {"system": platform.platform(), "config": vars(args),
              "clang": output("clang", "--version").splitlines()[0], "results": {}}
    if "Lean" in commands:
        report["lean"] = output("lean", "--version")
    print(f"Native {native} medians over {args.samples} runs after one warm-up")
    for n, (states, edges) in COUNTS.items():
        results = report["results"][n] = {}
        times, failures = {}, {}
        for name, cmd in commands.items():
            rows = measure(cmd, n, False, 1 if name == "QEMU" else args.samples)
            control = measure(cmd, n, True, 1 if name == "QEMU" else args.samples)
            results[name] = {"stability": rows, "no_more_votes": control}
            if name != "QEMU":
                times[name] = median(r["ns"] for r in rows)
                failures[name] = median(r["ns"] for r in control)
        summary = "   ".join(f"{name} {ns / 1e6:.3f} ms" for name, ns in times.items())
        if "Lean" in times:
            summary += f"   {times['Lean'] / times[native]:.2f}x"
            checked = median(r["ns"] + r["certificate_ns"] for r in results[native]["stability"])
            summary += f"   with Lean rank check {checked / 1e6:.3f} ms ({times['Lean'] / checked:.2f}x)"
        print(f"{n} ballot(s)  {states:7,d} states  {edges:9,d} actions   {summary}")
        negative = "   ".join(f"{name} {ns / 1e3:.2f} µs" for name, ns in failures.items())
        if "Lean" in times:
            checked = median(r["ns"] + r["certificate_ns"] for r in results[native]["no_more_votes"])
            negative += f"   with Lean witness check {checked / 1e3:.2f} µs"
        print(f"  repeated vote with witness   {negative}", flush=True)
        if "Lean" in times:
            for case in ("stability", "no_more_votes"):
                base = median(r["cpu_ns"] for r in results["Lean"][case])
                raw = median(r["cpu_ns"] for r in results[native][case])
                checked = median(r["cpu_ns"] + r["certificate_cpu_ns"] for r in results[native][case])
                print(f"  {case} thread CPU time   {native} {raw / 1e6:.4f} ms"
                      f"   with certificate {checked / 1e6:.4f} ms   Lean {base / 1e6:.4f} ms")

    print("Both verdicts and full counts checked for", ", ".join(commands))
    dest = work / "results.json"
    dest.write_text(json.dumps(report, indent=2, default=str) + "\n")
    print("Raw samples", dest)


if __name__ == "__main__":
    main()
