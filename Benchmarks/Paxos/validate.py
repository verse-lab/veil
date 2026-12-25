"""Audit a complete native run against the original Veil Paxos instance."""

import argparse
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import mmap
from pathlib import Path
import subprocess
import sys
import tempfile


def verify(oracle, chunk):
    result = subprocess.check_output([oracle, "--verify-rows", chunk])
    return json.loads(result)


def replay(words, submit):
    """Independently rediscover the FIFO using full wire keys, preserving order."""
    seen, queue = {0}, deque([0])
    offset = start = edges = 0
    while queue:
        expected = queue.popleft()
        if offset + 3 > len(words) or words[offset] != expected:
            raise ValueError(f"missing or out-of-order state {expected} at byte {8 * offset}")
        if words[offset + 1]:
            raise ValueError(f"reported violation at state {expected}")
        n = words[offset + 2]
        stop = offset + 3 + 2 * n
        if stop > len(words):
            raise ValueError(f"incomplete row at state {expected}")
        for i in range(offset + 4, stop, 2):
            target = words[i]
            if target not in seen:
                queue.append(target)
                seen.add(target)
        edges += n
        offset = stop
        # Keep each row together. Workers need only the states they check.
        if offset - start >= 1 << 20 or not queue:
            submit(words[start:offset])
            start = offset
    if offset != len(words):
        raise ValueError("unexpected rows after the queue emptied")
    return len(seen), edges


def validate(oracle, rows, jobs):
    if sys.byteorder != "little":
        raise RuntimeError("expected little-endian host")
    oracle = oracle.resolve(strict=True)
    with tempfile.TemporaryDirectory(dir=rows.parent) as tmp, ThreadPoolExecutor(jobs) as pool:
        chunks = []

        def submit(words):
            path = Path(tmp) / str(len(chunks))
            path.write_bytes(words)
            chunks.append(pool.submit(verify, oracle, path))

        with rows.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as data:
            with memoryview(data).cast("Q") as words:
                counts = replay(words, submit)
        print(f"FIFO replayed, {counts[0]:,} states and {counts[1]:,} edges", flush=True)
        states = edges = 0
        for i, future in enumerate(as_completed(chunks), 1):
            result = future.result()
            states += result["states"]
            edges += result["edges"]
            if i % 20 == 0:
                print(f"Veil checked {i}/{len(chunks)} chunks", flush=True)
        if (states, edges) != counts:
            raise ValueError("inconsistent validation counts")
        print(f"Veil matched all {states:,} states and {edges:,} ordered transitions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path, help="compiled ModelCheckerMain")
    parser.add_argument("rows", type=Path, help="complete native --rows file")
    parser.add_argument("-j", "--jobs", type=int, default=1)
    args = parser.parse_args()
    validate(args.oracle, args.rows, args.jobs)
