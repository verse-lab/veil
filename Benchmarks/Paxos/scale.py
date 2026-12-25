"""Time complete Paxos searches on matching CPU sets. Emit one JSON line per run."""

import argparse
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import time


def measure(command, cores):
    env = dict(os.environ, LEAN_NUM_THREADS=str(len(cores)))
    mask = ",".join(map(str, cores))
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic_ns()
    raw = subprocess.check_output(["taskset", "-c", mask, *command], env=env)
    wall_ns = time.monotonic_ns() - start
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime
    return dict(json.loads(raw), wall_ns=wall_ns, cpu_seconds=cpu, cpus=cores)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="native executable")
    parser.add_argument("--baseline", type=Path, help="interleave a second native executable")
    parser.add_argument("--max-ballot", type=int, default=3, choices=range(4))
    parser.add_argument("--oracle", type=Path, help="Lace oracle compiled at the same bound")
    parser.add_argument("--workers", type=int, nargs="+", default=[1, 2, 4, 8, 16])
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    cpus = sorted(os.sched_getaffinity(0))
    if args.rounds < 1 or any(w < 1 or w > min(255, len(cpus)) for w in args.workers):
        parser.error("use positive rounds and worker counts within the available CPU set")

    # Counts below were checked by replaying the complete ordered edge logs.
    expected = [(105, 373), (6801, 30618), (362361, 1858215), (17436705, 99029628)]
    visited, edges = expected[args.max_ballot]
    runs = {}
    for trial in range(args.rounds):
        for w in (reversed(args.workers) if trial % 2 else args.workers):
            options = ["--max-ballot", str(args.max_ballot), "--workers", str(w)]
            commands = {"native": [args.checker.resolve(), *options]}
            if args.baseline:
                commands["baseline"] = [args.baseline.resolve(), *options]
                if (trial + args.workers.index(w)) % 2 == 0:
                    commands = dict(reversed(commands.items()))
            if args.oracle:
                options = ["--fuel", str(visited + 1)] if w == 1 else ["--parallel", str(w)]
                commands["Lace"] = [args.oracle.resolve(), *options]
            for name, command in commands.items():
                sample = measure(command, cpus[:w])
                if (sample["verdict"], sample["visited"], sample["edges"]) != (1, visited, edges):
                    raise ValueError(f"{name}, {w} workers, unexpected result {sample}")
                if "steps" in sample and sample["steps"] != visited + 1:
                    raise ValueError(f"unexpected step count {sample}")
                sample.update(checker=name, workers=w, trial=trial + 1, max_ballot=args.max_ballot)
                print(json.dumps(sample), flush=True)
                runs.setdefault((name, w), []).append(sample)
    for (name, w), samples in runs.items():
        seconds = statistics.median(s["ns"] for s in samples) * 1e-9
        wall = statistics.median(s["wall_ns"] for s in samples) * 1e-9
        cpu = statistics.median(s["cpu_seconds"] / (s["wall_ns"] * 1e-9) for s in samples)
        print(f"{name:6s} {w:2d} workers  search {seconds:.6f}s  process {wall:.6f}s  "
              f"CPU/wall {cpu:.2f}", file=sys.stderr)


if __name__ == "__main__":
    main()
