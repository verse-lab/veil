"""Check Paxos FIFO discovery, grouped totals and worker counts against Veil."""

import argparse
import filecmp
import json
import os
from pathlib import Path
import subprocess
import tempfile

from validate import validate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

# Reachable states, ordered transitions (including duplicates), and nonempty
# groups for one through four ballots.
COUNTS = (
    (105, 373, 13),
    (6_801, 30_618, 34),
    (362_361, 1_858_215, 34),
    (17_436_705, 99_029_628, 34),
)


def result(*args):
    data = json.loads(subprocess.check_output(args))
    data.pop("ns", None)  # --verify-rows returns counts only.
    return data


def reject(*args):
    p = subprocess.run(args, capture_output=True)
    if p.returncode <= 0:
        raise AssertionError(f"expected a clean rejection from {args}, got {p.returncode}")


def check_summary(checker, out, full):
    audit = out / "audit"
    subprocess.run([HERE / "build.sh", audit, "-DTEST_AUDIT"], check=True)
    for bound, (states, edges, groups) in enumerate(COUNTS):
        args = ("--max-ballot", str(bound))
        expected = dict(verdict=1, visited=states, steps=states + 1, edges=edges)
        summary = (checker, *args, "--mode", "summary")
        # All sizes are cheap in summary mode. Include the final queue-empty
        # call exactly, and check that repeated runs rebuild the counts.
        completed = dict(expected, groups=groups)
        assert result(*summary) == completed
        assert result(*summary, "--fuel", str(states + 1), "--reps", "2") == completed
        if bound == 3 and not full:
            continue
        # TEST_AUDIT independently checks each row with a bitmap FIFO, then
        # compares every group's state count and four edge counters.
        assert result(audit, *args) == expected
        assert result(*summary, "--fuel", str(states)) == dict(
            expected, verdict=0, steps=states, groups=0)

    reject(checker, "--mode", "unknown")
    reject(checker, "--mode", "summary", "--workers", "2")
    for flag in ("--rows", "--states"):
        reject(checker, "--mode", "summary", flag, out / "unexpected")
        assert not (out / "unexpected").exists()
    for args in (("--mode", "summary"), ("--workers", "2"), ("--fuel", "1"), ("--reps", "2")):
        reject(audit, "--max-ballot", "0", *args)


def check_full(checker, out):
    # Compare every first discovery in the stock four-ballot search. --states
    # dumps the actual queue, without the post-search row replay.
    for w in (1, 16):
        run = result(checker, "--workers", str(w), "--states", out / f"full-{w}")
        assert run["verdict"] == 1 and run["steps"] == 17_436_706
        assert run["visited"] == 17_436_705 and run["edges"] == 99_029_628
    assert (out / "full-1").stat().st_size == 8 * 17_436_705
    assert filecmp.cmp(out / "full-1", out / "full-16", shallow=False)


def test(out, full):
    checker = out / "paxos"
    assembly = out / "paxos-asm"
    oracle = out / "ModelCheckerMain"
    native = (checker, "--max-ballot", "1")
    rows = out / "native.rows"
    reference = out / "lean.rows"
    subprocess.run([HERE / "build.sh", checker], check=True)
    subprocess.run([HERE / "build.sh", assembly, "--kraken"], check=True)
    check_summary(checker, out, full)
    subprocess.run([HERE / "build-oracle.sh", "1", out], check=True)

    for fuel in (0, 1, 200, 6801, 6802, 2**64 - 1):
        args = ("--fuel", str(fuel))
        expected = result(oracle, *args, "--rows", reference)
        assert result(assembly, "--max-ballot", "1", *args) == expected
        summary = result(*native, "--mode", "summary", *args)
        assert summary == dict(expected, groups=34 if fuel >= 6802 else 0), (fuel, summary, expected)
        for workers in (1, 2, 5):
            actual = result(*native, "--mode", "fifo", "--workers", str(workers), *args, "--rows", rows)
            assert actual == expected, (fuel, workers, actual, expected)
            assert rows.read_bytes() == reference.read_bytes(), (fuel, workers)
            assert actual["verdict"] == int(fuel >= 6802)
    assert actual["visited"] == 6801 and actual["edges"] == 30618
    parallel = json.loads(subprocess.check_output(
        [oracle, "--parallel", "4"], env=dict(os.environ, LEAN_NUM_THREADS="4")))
    for field in ("verdict", "visited", "edges"):
        assert actual[field] == parallel[field], (field, actual, parallel)
    for workers in (1, 4):
        result(*native, "--workers", str(workers), "--reps", "2",
               "--states", out / f"states-{workers}")
    assert (out / "states-1").read_bytes() == (out / "states-4").read_bytes()
    validate(oracle, rows, 1)
    reject(checker, "--max-ballot", "4")
    reject(*native, "--workers", "0")
    reject(*native, "--workers", "256")
    reject(oracle, "--parallel", "0")
    reject(*native, "--fuel", "-1")
    reject(*native, "--fuel", "6801", "--states", out / "incomplete")
    assert not (out / "incomplete").exists()

    # Keep the header and lengths intact and change just the first action label.
    bad = bytearray(rows.read_bytes())
    bad[24] ^= 1
    rows.write_bytes(bad)
    reject(oracle, "--verify-rows", rows)
    # A prefix containing only the first valid row is locally right but not closed.
    rows.write_bytes(reference.read_bytes()[:24 + 2 * 16])
    result(oracle, "--verify-rows", rows)
    try:
        validate(oracle, rows, 1)
    except ValueError as exc:
        assert "missing or out-of-order state" in str(exc)
    else:
        raise AssertionError("accepted an incomplete discovery log")

    # Break the protocol by ignoring prior votes. A quorum can now decide
    # a different value in the second ballot. Inspect the returned witness.
    mutant = out / "unsafe"
    subprocess.run([HERE / "build.sh", mutant, "-DTEST_IGNORE_PRIOR_VOTES"], check=True)
    witness = result(mutant, "--max-ballot", "1")
    asm_mutant = out / "unsafe-asm"
    subprocess.run([HERE / "build.sh", asm_mutant, "--kraken",
                    "-DTEST_IGNORE_PRIOR_VOTES"], check=True)
    assert result(asm_mutant, "--max-ballot", "1") == witness
    # A failing summary must recover the earliest FIFO witness, respecting
    # fuel even when the violation is one step beyond the budget.
    unsafe = (mutant, "--max-ballot", "1", "--mode", "summary")
    assert result(*unsafe, "--reps", "2") == dict(witness, groups=0)
    assert result(*unsafe, "--fuel", str(witness["steps"])) == dict(witness, groups=0)
    short = ("--fuel", str(witness["steps"] - 1))
    prefix = result(mutant, "--max-ballot", "1", *short)
    assert prefix["verdict"] == 0
    assert result(*unsafe, *short) == dict(prefix, groups=0)
    for workers in (2, 5):
        parallel = result(mutant, "--max-ballot", "1", "--workers", str(workers))
        assert witness == parallel
    assert witness["verdict"] == 4 and witness["failed"] == 1
    assert len(witness["states"]) == len(witness["labels"]) + 1 == 13
    assert witness["states"][0] == 0
    final = witness["states"][-1]
    lanes = (final & 0x7fff, final >> 15)
    assert all((lane >> 12).bit_count() >= 2 for lane in lanes)
    assert (lanes[0] >> 10) & 3 != (lanes[1] >> 10) & 3
    if full:
        check_full(checker, out)
        result(assembly, "--states", out / "full-asm")
        assert filecmp.cmp(out / "full-1", out / "full-asm", shallow=False)
    print("Paxos regressions passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also audit all 17M native discoveries")
    args = parser.parse_args()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        test(Path(directory), args.full)
