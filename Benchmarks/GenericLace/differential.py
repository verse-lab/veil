"""Compare the native FIFO and replay with a Python search that records edges on discovery."""
import argparse
from collections import deque
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Wide frontiers have overlapping successors from different parents. Change
# the action order to change which parent wins. A stride of zero makes a chain.
CASES = {"cycle": (1, 0), "permuted": (5, 0), "both": (3, 1),
         "assertion": (7, 2), "chain": (0, 2)}
SOURCE = r"""
#include "engine.h"
static void init(Initial *out) {
    unsigned roots[] = {1, 2, 1, 0, 2};
    for (unsigned i = 0; i < 5; i++) lace_initial(out, roots[i]);
}

static void expand(unsigned s, Row *out, unsigned stride, unsigned fault) {
    if (fault && s >= 4096 && s % 17 == 0) {
        out->assertion = true;
        out->error = -(int64_t)s;
        if (fault == 1) out->failed = s;
    }
    lace_emit(out, 0, s, 3);
    lace_emit(out, 1, 0, 2);
    unsigned width = stride ? 8 : 1;
    for (unsigned i = 0; i <= width; i++) {
        unsigned next = s * (stride ? 5 : 1) + 1 + (s + stride*i) % width;
        lace_emit(out, 10*s + i, next % 16384, 1 + i % 3);
    }
}
"""


def fixture():
    source = SOURCE
    for name, (stride, fault) in CASES.items():
        source += f"static void {name}(uint32_t s, Row *r) {{ expand(s, r, {stride}, {fault}); }}\n"
    source += "const Model models[] = {\n"
    source += "".join(f'    {{"{name}", 14, init, {name}}},\n' for name in CASES)
    return source + "};\nconst size_t model_count = sizeof(models) / sizeof(*models);\n"


def oracle(stride, fault, fuel):
    roots = [1, 2, 1, 0, 2]
    parent = dict.fromkeys(roots)
    todo = deque(reversed(parent))
    result = dict(verdict=0, steps=0, edges=0, duplicates=0, self_loops=0)
    for step in range(1, fuel + 1):
        result["steps"] = step
        if not todo:
            result["verdict"] = 1
            break
        s = todo.popleft()
        if fault and s >= 4096 and s % 17 == 0:
            result.update(dict(verdict=4, failed=s) if fault == 1 else dict(verdict=6, error=-s))
            states, labels, indices = [s], [], []
            while parent[s] is not None:
                s, label, index = parent[s]
                states.append(s)
                labels.append(label)
                indices.append(index)
            result.update(initial_index=roots.index(s), states=states[::-1],
                          labels=labels[::-1], indices=indices[::-1])
            break
        row = [(0, s)] * 3 + [(1, 0)] * 2
        for i in range(9 if stride else 2):
            target = 5*s + (s + stride*i) % 8 if stride else s
            row.extend([(10*s + i, (target + 1) % 16384)] * (1 + i % 3))
        for index, (label, child) in enumerate(row):
            result["edges"] += 1
            result["self_loops"] += child == s
            if child in parent:
                result["duplicates"] += 1
            else:
                parent[child] = (s, label, index)
                todo.append(child)
    return dict(result, visited=len(parent))


def check(exe, workers):
    subprocess.run(["clang", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread",
                    "-I", HERE, HERE / "engine.c", HERE / "main.c", "-x", "c", "-", "-o", exe],
                   input=fixture(), text=True, check=True)
    for name, args in CASES.items():
        done = oracle(*args, 20000)
        for fuel in (0, 2, 2047, 4097, done["steps"] - 1, done["steps"], 20000):
            expected = done if fuel >= done["steps"] else oracle(*args, fuel)
            for n in workers:
                cmd = [exe, name, "--fuel", str(fuel)]
                if n != 1:
                    cmd += ["--workers", str(n)]
                actual = json.loads(subprocess.check_output(cmd))
                del actual["ns"]
                for key in expected.keys() | actual.keys():
                    assert actual.get(key) == expected.get(key), (name, fuel, n, key)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", nargs="+", type=int, default=[1])
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp) / "fixture", parser.parse_args().workers)
    print("Synthetic FIFO and replay checks passed")
