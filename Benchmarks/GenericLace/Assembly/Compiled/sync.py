"""Synchronize the two embedded FIFO bodies with their Lean Kraken quotations."""

import argparse
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
BRIDGE = HERE / "Bridge.c"


def updated(text):
    for isa in ("X64", "Arm64"):
        source = (HERE.parents[1] / f"Code{isa}.lean").read_text()
        body, = re.findall(r"^def fixed : Program := ⸨prog\|([^⸩]+)⸩", source, re.M)
        first, *instructions = body.strip().splitlines()
        assert first == "lace:" and instructions[-1] == "lace_next:"
        start = f"    /* BEGIN {isa} */\n"
        end = f"    /* END {isa} */"
        before, tail = text.split(start)
        _, after = tail.split(end)
        lines = "".join('    "' + line.replace("lace_", "Lveil_lace_") + '\\n"\n'
                        for line in instructions)
        text = before + start + lines + end + after
    return text


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if Bridge.c is stale")
    args = parser.parse_args()
    original = BRIDGE.read_text()
    expected = updated(original)
    if args.check:
        if expected != original:
            raise SystemExit(f"{BRIDGE} is out of sync. Run {__file__} to regenerate")
    else:
        BRIDGE.write_text(expected)
