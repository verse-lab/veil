"""Assemble the Lean quotation or embed a linked consistency function for checking."""

import argparse
from pathlib import Path

from worker_elf import function

HERE = Path(__file__).resolve().parent


def assembly(isa):
    source = (HERE / f"Consistency{isa}.lean").read_text()
    body = source.split("def prog : Program := ⸨prog|", 1)[1].split("⸩", 1)[0]
    print(f"""
.text
.balign 4
.globl paxos_consistency
.hidden paxos_consistency
.type paxos_consistency, %function
{body}
.size paxos_consistency, .-paxos_consistency
""")


def proof(isa, binary):
    offset, address, code = function(binary, 62 if isa == "X64" else 183, "paxos_consistency")
    if not code or (isa == "Arm64" and address % 4):
        raise ValueError("empty or misaligned function")
    template = (HERE / "Linked.lean.in").read_text()
    print(f"-- {len(code)} bytes from file offset {offset:#x}, address {address:#x}")
    print(template.replace("@ISA@", isa).replace("@ADDRESS@", hex(address))
          .replace("@BYTES@", str(list(code))))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=["X64", "Arm64"])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--assembly", action="store_true")
    group.add_argument("--proof", metavar="EXECUTABLE", type=Path)
    args = parser.parse_args()
    if args.assembly:
        assembly(args.isa)
    else:
        proof(args.isa, args.proof)
