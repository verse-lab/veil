"""Time fresh searches on one or more packed Lasso --run builds."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "Veil/Core/Tools/Assembly"))
import image
from library import TEMPORAL, prepare

CYCLE = TEMPORAL / "Cycle"
PACKED = CYCLE / "Packed"


def host_isa():
    return {"x86_64": "X64", "aarch64": "Arm64"}[platform.machine()]


def engine(isa):
    """Assemble the entire model-independent prefix through lasso_edge."""
    arch, _ = image.FIFO["TARGETS"][isa]
    fixed = image.FIFO["quotation"](image.GENERIC / f"Code{isa}.lean", "fixed")
    monitor = image._actions(PACKED / isa / "Monitor.s", isa)
    return image.FIFO["assemble"](fixed + monitor, f"{arch}-linux-gnu")


def link(build, isa):
    work = build / "bench"
    work.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        exe = Path(tmp) / "Bench"
        subprocess.run(["clang", "-fuse-ld=lld", "-no-pie", "-Wall", "-Wextra", "-Werror",
                        "-std=c11", "-O3", HERE / "Bench.c", build / "lace.s", "-o", exe], check=True)
        _, machine = image.FIFO["TARGETS"][isa]
        function = image.FIFO["function"]
        _, address, code = function(exe, machine, "lace")
        fixed = engine(isa)
        if not code.startswith(fixed) or len(code) == len(fixed):
            raise ValueError(f"{exe} does not contain the packed FIFO and monitor followed by a plug-in")
        if code != function(build / "runner", machine, "lace")[2]:
            raise ValueError(f"{exe} differs from the original runner at lace")
        exe = exe.replace(work / "Bench")
    return exe, {"address": hex(address), "engine_bytes": len(fixed),
                 "engine_sha256": hashlib.sha256(fixed).hexdigest(),
                 "plugin_bytes": len(code) - len(fixed),
                 "lace_sha256": hashlib.sha256(code).hexdigest()}


def measure(exe, name, bound, roots, rounds, checks, cpu):
    if (type(bound) is not int or not 0 <= bound < 2**40 or bound % 8 or
            not isinstance(roots, list) or len(roots) >= 2**24 or
            any(type(k) is not int or not 0 < k <= bound or k % 8 for k in roots)):
        raise ValueError(f"invalid property inputs for {name}")
    inputs = [str(bound), *map(str, roots)]
    cli = json.loads(subprocess.check_output([exe.parents[1] / "runner", name, *inputs]))
    prefix = [] if cpu is None else ["taskset", "-c", str(cpu)]
    record = json.loads(subprocess.check_output([*prefix, exe, str(rounds), str(checks), *inputs]))
    code = record["code"]
    if cli["verdict"] == "holds":
        match = code == cli["explored_keys"] + 2 and record["bad"] == 0
    else:
        match = code == 1 and record["bad"] == cli["bad"] == cli["path"][-1]
    if not match or len(record["ns"]) != rounds:
        raise ValueError(f"CLI mismatch or missing samples for {name}")
    samples = [elapsed / checks for elapsed in record["ns"]]
    record.update(property=name, verdict=cli["verdict"], median_ns=median(samples),
                  min_ns=min(samples), max_ns=max(samples))
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="append", required=True, type=Path,
                        help="packed --run build directory (repeat for each model)")
    parser.add_argument("--inputs", type=Path,
                        help="reuse Inputs.lean JSON lines for a single build")
    parser.add_argument("--rounds", default=15, type=int)
    parser.add_argument("--checks", default=100000, type=int, help="searches per property per round")
    parser.add_argument("--cpu", type=int, help="pin the measurement to this logical CPU")
    args = parser.parse_args()
    if not (0 < args.rounds < 2**63 and 0 < args.checks < 2**63):
        parser.error("rounds and checks must be positive integers below 2^63")
    if args.inputs and len(args.build) != 1:
        parser.error("use --inputs with a single matching --build")
    if not sys.platform.startswith("linux") or platform.machine() not in ("x86_64", "aarch64"):
        parser.error("requires a Linux x86-64 or AArch64 host")
    isa = host_isa()
    paths = None if args.inputs else prepare(isa)
    for folder in args.build:
        build = folder.resolve()
        if not (build / "Check.olean").is_file() or not (build / "runner").is_file():
            parser.error(f"expected a completed --run directory in {build}")
        exe, binding = link(build, isa)
        print(f"Benchmark ELF: {exe}")
        print(f"{binding['engine_bytes']} shared bytes, {binding['plugin_bytes']} plug-in bytes. "
              f"Engine SHA-256 {binding['engine_sha256']}", flush=True)
        if args.inputs:
            raw = args.inputs.read_text()
        else:
            env = dict(os.environ, LEAN_PATH=f"{build}:{paths}")
            raw = subprocess.check_output(["lean", "--run", CYCLE / "Inputs.lean"],
                                          text=True, env=env)
        (exe.parent / "inputs.jsonl").write_text(raw)
        results = []
        for name, (bound, roots) in map(json.loads, raw.splitlines()):
            record = measure(exe, name, bound, roots, args.rounds, args.checks, args.cpu)
            print(f"{name} {record['verdict']}, {record['discoveries']} discoveries, "
                  f"{record['median_ns']:.2f} ns/search including reset "
                  f"({record['min_ns']:.2f}–{record['max_ns']:.2f})", flush=True)
            results.append(record)
        if not results:
            parser.error(f"no selected properties in {build}")
        report = dict(isa=isa, rounds=args.rounds, checks=args.checks, cpu=args.cpu,
                      binding=binding, results=results)
        (exe.parent / "results.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
