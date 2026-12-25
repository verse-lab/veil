"""Compare the ARM64 worker block proved in KernelArm64.lean with the linked binary."""

import argparse
from pathlib import Path
import re
import struct

from worker_elf import assemble, check_worker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_name("KernelArm64.lean").read_text()
    listing = source.split("def block : Program := ⸨prog|", 1)[1].split("⸩", 1)[0]
    fields = source.split("def codeWords : List Nat := [", 1)[1].split("]", 1)[0]
    words = [int(x.strip(), 16) for x in fields.split(",")]
    if not re.fullmatch(r"[\s,0-9a-fx]+", fields) or len(words) != 9:
        raise ValueError("expected nine literal instruction words")
    code = struct.pack("<9I", *words)
    if code != assemble(listing, "aarch64-linux-gnu"):
        raise ValueError("the assembler disagrees with the instruction words in Lean")
    offset, address, relative = check_worker(args.executable, 183, code, align=4)
    print(f"ARM64 .text run_worker+{relative:#x}: {len(code)} bytes match KernelArm64.lean "
          f"at address {address:#x}, file offset {offset:#x}")


if __name__ == "__main__":
    main()
