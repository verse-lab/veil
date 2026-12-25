"""Measure runtime vs direct binding of one unchanged model on the same generic FIFO."""

import argparse
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Paxos"))
from scale import measure


def build(obj, tmp, binding):
    # Recompile both engines with exactly the same flags and link the same
    # objects. Only the binding of expand differs. No link-time optimization.
    flags = ["-DLACE_STATIC_EXPAND=paxos_four"] if binding == "direct" else []
    subprocess.run(["clang", "-pthread", "-O3", "-march=native", "-std=c11",
                    "-Wall", "-Wextra", "-Werror", "-DKRAKEN_MARK", *flags,
                    "-ffunction-sections", "-fdata-sections", "-c", HERE / "engine.c",
                    "-o", tmp / "engine.o"], check=True)
    objects = ["mark", "main", "models", "simple", "philosophers", "paxos_model", "unsafe"]
    subprocess.run(["clang", "-pthread", "-march=native", "-fuse-ld=lld",
                    "-Wl,--gc-sections", tmp / "engine.o", *(obj / f"{s}.o" for s in objects),
                    "-o", tmp / binding], check=True)
    return tmp / binding


def run(binaries, workers, rounds):
    cpus = sorted(os.sched_getaffinity(0))
    times = {(k, w): [] for k in binaries for w in workers}
    for i in range(rounds):
        for w in (workers if i % 2 == 0 else reversed(workers)):
            for name in (binaries if i % 2 == 0 else reversed(binaries)):
                r = measure([binaries[name], "paxos-4", "--workers", str(w)], cpus[:w])
                observations = ("verdict", "visited", "steps", "edges", "duplicates", "self_loops")
                if tuple(r[k] for k in observations) != (1, 17436705, 17436706, 99029628, 81592924, 26582688):
                    raise ValueError(f"{name} returned unexpected result {r}")
                times[name, w].append(r["wall_ns"] * 1e-9)
    for w in workers:
        for name in binaries:
            samples = times[name, w]
            print(f"{w:3d} workers {name:8s} median {statistics.median(samples):.4f}s "
                  f"range {min(samples):.4f} to {max(samples):.4f}s")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="host build from build.sh with -march=native")
    parser.add_argument("--rounds", default=5, type=int)
    parser.add_argument("--workers", nargs="+", type=int, default=[1])
    args = parser.parse_args()
    if args.rounds < 1 or any(w < 1 or w > min(255, len(os.sched_getaffinity(0))) for w in args.workers):
        parser.error("use positive rounds and worker counts within the available CPU set")
    with tempfile.TemporaryDirectory() as d:
        obj = Path(str(args.checker.resolve()) + ".d")
        run({k: build(obj, Path(d), k) for k in ("generic", "direct")}, args.workers, args.rounds)
