"""Check FIFO semantics, model callbacks and optional ARM64 parity."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Distinct states, successes including duplicates, and self-loops.
SAFE = {
    "simple": (16, 32, 0),
    "philosophers": (14, 27, 0),
    "paxos-1": (105, 373, 144),
    "paxos-2": (6801, 30618, 10368),
    "paxos-3": (362361, 1858215, 555696),
    "paxos-4": (17436705, 99029628, 26582688),
}


def run(cmd, model, fuel=None, workers=1):
    args = [] if fuel is None else ["--fuel", str(fuel)]
    if workers != 1:
        args += ["--workers", str(workers)]
    r = json.loads(subprocess.check_output([*cmd, model, *args]))
    del r["ns"]
    return r


def reject(cmd, *args):
    p = subprocess.run([*cmd, *args], capture_output=True)
    assert p.returncode > 0 and not p.stdout, (args, p)


def engine_tests(tmp):
    exe = tmp / "fixtures"
    subprocess.run(["clang", "-pthread", "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror",
                    HERE / "engine.c", HERE / "main.c", HERE / "test_models.c", "-o", exe],
                   check=True)
    cmd = [exe]
    # Lace reverses first representatives and retains each original index.
    assert run(cmd, "runs") == dict(verdict=4, visited=5, steps=5, edges=200058,
        duplicates=200056, self_loops=21, failed=90, initial_index=3,
        states=[4, 7, 6], labels=[122, 124], indices=[9, 9])
    assert run(cmd, "runs", 4)["verdict"] == 0
    assert run(cmd, "assumptions", 0)["verdict"] == 3
    assert run(cmd, "empty")["steps"] == 1
    assert run(cmd, "deadlock")["verdict"] == 5
    assert run(cmd, "all")["verdict"] == 4
    a = run(cmd, "assertion")
    assert a["verdict"] == 6 and a["error"] == -47
    # Cross multiple queue reallocations. Assertion error 0 is valid.
    a = run(cmd, "linear", 2**64 - 1)
    assert a["error"] == 0 and a["states"] == list(range(5001)) and a["indices"] == [0] * 5000
    for name in ("many-roots", "many-edges", "invalid", "zero", "wide", "unknown"):
        reject(cmd, name)
    for n in ("0", "256", "-1"):
        reject(cmd, "runs", "--workers", n)
    for fuel in ("-1", " 1", "1x", str(2**64), ""):
        reject(cmd, "runs", "--fuel", fuel)


QUORUMS = (3, 5, 6, 7)


def ballot(d):
    if d < 9:
        return max(0, d - 1), 0, 0
    return QUORUMS[((d - 9) // 8) % 4], (d - 9) // 32 + 1, (d - 9) % 8


def unsafe_row(state):
    """Independently replay the two-ballot mutant with unrestricted proposals."""
    digits = [state & 127, state >> 7]
    lanes = list(map(ballot, digits))
    above = [lanes[1][0] | lanes[1][2], 0]

    def edge(label, b, d):
        return label, state + ((d - digits[b]) << (7 * b))

    for b, d in enumerate(digits):
        if not d:
            yield edge(b + 1, b, 1)
    for a in range(3):
        for b, (r, p, v) in enumerate(lanes):
            if digits[b] and not (above[b] | r | v) & (1 << a):
                r |= 1 << a
                d = 9 + 32 * (p - 1) + 8 * QUORUMS.index(r) + v if p else 1 + r
                yield edge(10 + a, b, d)
    for b, (r, p, _) in enumerate(lanes):
        if not p and r in QUORUMS:
            for value in range(3):
                yield edge(21 + b, b, 9 + 32 * value + 8 * QUORUMS.index(r))
    for a in range(3):
        for b, (_, p, v) in enumerate(lanes):
            if p and not above[b] & (1 << a):
                yield edge(30 + a, b, digits[b] - v + (v | (1 << a)))


def models(cmds, full, workers):
    def compare(name, fuel=None):
        expected = run(cmds[0], name, fuel)
        for cmd in cmds:
            for n in workers:
                if cmd == cmds[0] and n == 1:
                    continue
                assert run(cmd, name, fuel, n) == expected, (cmd, name, fuel, n)
        return expected

    for name, (states, edges, loops) in SAFE.items():
        assert compare(name, 0)["steps"] == 0
        if name == "paxos-4" and not full:
            assert compare(name, 10000)["visited"] == 25635
            continue
        done = dict(verdict=1, visited=states, steps=states + 1, edges=edges,
                    duplicates=edges - states + 1, self_loops=loops)
        assert compare(name, states) == dict(done, verdict=0, steps=states), name
        assert compare(name, states + 1) == done, name

    before = dict(verdict=0, visited=9094, steps=6817, edges=29381, duplicates=20288, self_loops=8617)
    assert compare("paxos-unsafe", 6817) == before
    trace = compare("paxos-unsafe", 6818)
    assert trace == compare("paxos-unsafe")
    states, labels, indices = (trace.pop(k) for k in ("states", "labels", "indices"))
    assert trace == dict(before, verdict=4, steps=6818, failed=1, initial_index=0)
    assert states[0] == 0 and len(states) == 13 and len(labels) == len(indices) == 12
    for x, y, label, index in zip(states, states[1:], labels, indices):
        row = list(unsafe_row(x))
        assert row[index] == (label, y) and index == [s for _, s in row].index(y)
    _, p, v = ballot(states[-1] & 127)
    _, q, w = ballot(states[-1] >> 7)
    assert p != q and min(v.bit_count(), w.bit_count()) >= 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--arm64", type=Path, help="also run a static ARM64 build under qemu-aarch64")
    parser.add_argument("--full", action="store_true", help="finish the four-ballot search")
    parser.add_argument("--workers", type=int, nargs="+", default=[1])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        engine_tests(Path(tmp))
    commands = [[args.checker.resolve()]]
    if args.arm64:
        commands.append(["qemu-aarch64", args.arm64.resolve()])
    models(commands, args.full, args.workers)
    print("Generic Lace regressions passed")
