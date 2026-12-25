"""Compare the loop fragment proved in KernelX64.lean with the linked x86-64 FIFO worker."""

import argparse
import ast
from pathlib import Path

from worker_elf import assemble, check_worker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_name("KernelX64.lean").read_text()
    listing = source.split("def block : Program := ⸨prog|", 1)[1].split("⸩", 1)[0]
    literals = source.split("def codeBytes : List (List UInt8) := ", 1)[1].split("\n\n", 1)[0]
    chunks = [bytes(group) for group in ast.literal_eval(literals)]
    assembled = [assemble(line, "x86_64-linux-gnu") for line in listing.strip().splitlines()]
    if assembled != chunks:
        raise ValueError("the assembler disagrees with the instruction bytes or widths in Lean")
    code = b"".join(chunks)
    offset, address, relative = check_worker(args.executable, 62, code)
    print(f"x86-64 .text run_worker+{relative:#x}: {len(code)} bytes match KernelX64.lean "
          f"at address {address:#x}, file offset {offset:#x}")


if __name__ == "__main__":
    main()
