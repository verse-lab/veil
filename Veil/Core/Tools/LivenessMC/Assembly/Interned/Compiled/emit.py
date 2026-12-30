"""Embed the same checker image as Linked/check.py in a compiled Veil model."""

import json
from pathlib import Path
import re
import sys
import tempfile

if sys.version_info < (3, 10):
    sys.exit("Lasso assembly requires Python 3.10 or later")

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE))
from Linked import check as linked


def darwin(assembly):
    """Use Darwin external names and local conditional branch targets."""
    exported = set(re.findall(r"^\.globl (\w+)$", assembly, re.M))
    renamed = {label: ("_" if label in exported else "Lveil_") + label
               for label in linked.labels(assembly)}
    lines = (line for line in assembly.splitlines()
             if not line.startswith((".type ", ".size ", ".section .note.GNU-stack")))
    return linked.rename("\n".join(lines), renamed) + "\n"


def assembly(arch):
    with tempfile.TemporaryDirectory() as work:
        out = Path(work)
        linked.sections(arch, out)
        return (out / "combined.s").read_text()


def source():
    # Keep the generated C self-contained. The normal compiled model cache
    # then covers all headers, C glue and machine instructions together.
    pieces = ["\n"]
    for name in ("Pass.h", "Prune/Prune.h", "Prune/Drive.h", "Path/Path.h",
                 "Outer/Branches.h", "Compiled/Api.h", "Compiled/Search.c",
                 "Compiled/Witness.c", "Compiled/PairWitness.c", "Compiled/Bridge.c"):
        text = (BASE / name).read_text()
        pieces.extend(line + "\n" for line in text.splitlines()
                      if not line.startswith(('#include "', '#pragma once')))
    for directive, macro, arch in (("if", "__x86_64__", "X64"), ("elif", "__aarch64__", "Arm64")):
        code = assembly(arch)
        pieces.append(f"#{directive} defined({macro})\n#ifdef __APPLE__\n")
        pieces.append(f"__asm__({json.dumps(darwin(code))});\n#else\n")
        pieces.append(f"__asm__({json.dumps(code)});\n#endif\n")
    pieces.append('#else\n#error "Lasso assembly requires x86-64 or ARM64"\n#endif\n')
    return "".join(pieces)


if __name__ == "__main__":
    print(source(), end="")
