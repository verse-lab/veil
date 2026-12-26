"""Exercise the experimental compact FIFO against the original x86-64 loop."""

import argparse
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "Veil/Core/Tools/Assembly"))
from elf import quotation
from library import GENERIC


def build(out, actions, fault=None):
    files = []
    for name, body in [("wide", quotation(GENERIC / "CodeX64.lean", "fixed")),
                       ("compact", (HERE / "compact.s").read_text())]:
        asm = out / f"{name}.s"
        asm.write_text(f".text\n.balign 4\n.globl {name}\n.type {name},%function\n"
                       + (body + actions).replace("lace", name)
                       + f'.size {name},.-{name}\n.section .note.GNU-stack,"",%progbits\n')
        files.append(asm)
    exe = out / "bench"
    flags = [] if fault is None else [f"-DFAULT={fault}"]
    subprocess.run(["clang", "-O3", "-std=c11", "-Wall", "-Wextra", "-Werror",
                    *flags, HERE / "bench.c", *files, "-o", exe], check=True)
    return exe


def run(out, small, pairs):
    example = HERE.parents[1] / "ExampleX64.lean"
    for fault in (0, 1):
        prefix = quotation(example, "faultPrefix") if fault else ""
        subprocess.run([build(out, prefix + quotation(example, "exampleCode"), fault)], check=True)
    if small:
        return
    exe = build(out, (HERE.parent / "actions.s").read_text())
    order = [w for i in range(pairs) for w in ("48" if i % 2 else "84")]
    seconds = subprocess.check_output([exe, *order], text=True).splitlines()
    for width in ("8", "4"):
        samples = [float(t) for w, t in zip(order, seconds, strict=True) if w == width]
        if samples:
            print(f"{width}-byte slots, median {median(samples):.3f} s, runs {samples}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small", action="store_true", help="only run the 16-state tests")
    parser.add_argument("--pairs", type=int, default=6, help="timed pairs after validation, 0 for checks only")
    args = parser.parse_args()
    if args.pairs < 0:
        parser.error("--pairs must be nonnegative")
    with TemporaryDirectory() as tmp:
        run(Path(tmp), args.small, args.pairs)
