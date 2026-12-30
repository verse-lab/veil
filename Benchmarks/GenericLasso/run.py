"""Time the interned Lasso pass and rechecks against compiled Lean."""
import argparse
import csv
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLS = ROOT / "Veil/Core/Tools"
PRUNE = TOOLS / "LivenessMC/Assembly/Interned/Prune"
sys.path.insert(0, str(TOOLS / "Assembly"))
from elf import function

GRAPHS = ("acyclic", "accepting", "nested", "exhausted")


def build(out, proof, arch):
    libs = {"Lasso": "Lasso", "Lentil": "lentil", "Aesop": "aesop", "Batteries": "batteries"}
    subprocess.run(["lake", "build", "+Lasso.InternNat.Check:c.o.export",
                    *[name + ":static" for name in libs]], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-c", out / "Bench.c", HERE / "Bench.lean"],
                   cwd=ROOT, check=True)
    paths = [ROOT / f".lake/packages/{pkg}/.lake/build/lib/lib{pkg}_{name}.a" for name, pkg in libs.items()]
    paths.insert(0, ROOT / ".lake/packages/Lasso/.lake/build/ir/Lasso/InternNat/Check.c.o.export")
    subprocess.run(["leanc", "-O3", "-DNDEBUG", out / "Bench.c", *paths, "-o", out / "leanbench"],
                   cwd=ROOT, check=True)
    src = proof / arch
    native = out / "nativebench"
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld",
                    "-I", PRUNE, src / "search.s", HERE / "Native.c",
                    "-o", native], check=True)

    # The proof harness and timed driver have different entry points. The
    # complete assembly region uses only relative branches and must match.
    machine = 62 if arch == "X64" else 183
    for name in ("lasso_search_image", "lasso_pass", "lasso_offer", "lasso_drive"):
        original = function(src / "test", machine, name)[2]
        timed = function(native, machine, name)[2]
        if not original or timed != original:
            raise ValueError(f"{name} differs from the proof build")
        print(f"Matched {len(timed)} bytes starting at {name}", flush=True)


def measure(out, n, repeats, cpu):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with (out / f"trials-{n}.csv").open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow("mode n repetition impl elapsed_ms first total digest anchor members regions options".split())
        for mode, name in enumerate(GRAPHS):
            times = {"lean": [], "native": []}
            expected = None
            for i in range(repeats + 1):
                for impl in (("native", "lean") if i % 2 else ("lean", "native")):
                    command = ["taskset", "-c", str(cpu), out / f"{impl}bench", str(mode), str(n)]
                    output = subprocess.check_output(command, env=env, text=True)
                    ns, *result = map(int, output.split())
                    if expected is None:
                        expected = result
                    if result != expected or len(result) != 7:
                        raise ValueError(f"{name} {impl} mismatch {result}, expected {expected}")
                    writer.writerow([name, n, i, impl, ns / 1e6, *result])
                    file.flush()
                    if i:
                        times[impl].append(ns / 1e6)
            lean, native = (statistics.median(times[k]) for k in ("lean", "native"))
            print(f"{n} {name} {expected[1]} expansions, Lean {lean:.3f} ms, "
                  f"native {native:.3f} ms, {lean/native:.2f}x", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, help="build directory printed by Prune/check.py")
    parser.add_argument("--size", type=int, nargs="+", default=[250000])
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    args = parser.parse_args()
    arch = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not arch or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    if args.repeats < 1 or any(n < 2 or n > 100000000 for n in args.size):
        parser.error("use positive repeats and graph sizes from 2 to 100000000")
    if args.cpu not in os.sched_getaffinity(0):
        parser.error("CPU is unavailable to this process")
    proof = args.proof.resolve()
    if not all((proof / arch / src).is_file() for src in ("PruneLinked.olean", "DriveImage.olean", "search.s")):
        parser.error("pass the directory from a completed host Prune/check.py run")
    out = Path(tempfile.mkdtemp(prefix="lasso-time-", dir=ROOT / ".lake/veil-assembly"))
    print(f"Output directory: {out}", flush=True)
    build(out, proof, arch)
    for n in args.size:
        measure(out, n, args.repeats, args.cpu)


if __name__ == "__main__":
    main()
