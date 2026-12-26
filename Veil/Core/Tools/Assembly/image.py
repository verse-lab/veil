"""Link model code with the Lace FIFO and bind Lace or Lasso to the linked ELF bytes."""

from pathlib import Path
import re
import subprocess

from elf import TARGETS, assemble, function, quotation
from library import GENERIC


def _actions(path: Path, isa: str) -> str:
    """Keep the input to Clang and the Lean program quotation identical."""
    comment = "#" if isa == "X64" else "//"
    lines = []
    for i, raw in enumerate(path.read_text().splitlines(), 1):
        line = raw.partition(comment)[0].strip()
        if not line:
            continue
        if re.fullmatch(r"[a-zA-Z_.][a-zA-Z0-9_.]*:", line):
            lines.append(line)
        elif re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_.]*(?:[ \t]+[a-zA-Z0-9_.$%#,+()\[\] \t-]+)?", line):
            lines.append("  " + line)
        else:
            raise ValueError(f"{path}:{i}: expected a single instruction or label")
    if not lines:
        raise ValueError(f"{path}: missing action code")
    return "\n".join(lines) + "\n"


def _widths(body: str, target: str, linked: bytes) -> list[int]:
    # Kraken indexes directives including zero-size labels. Ask the assembler
    # for the distance across each line after short/long branch selection.
    # The instrumented assembly must have exactly the original text prefix.
    lines = body.splitlines()
    marked = "".join(f".LlaceLine{i}:\n{line}\n" for i, line in enumerate(lines))
    marked += f".LlaceLine{len(lines)}:\n"
    marked += "".join(f".byte .LlaceLine{i + 1} - .LlaceLine{i}\n" for i in range(len(lines)))
    measured = assemble(marked, target)
    if measured[:-len(lines)] != linked:
        raise ValueError("instruction widths do not correspond to the linked x86-64 code")
    return list(measured[-len(lines):])


def _module(isa: str, code: str, address: int, linked: bytes, widths: list[int], fifo: bool) -> str:
    program = "(prog code)" if fifo else "code"
    if isa == "X64":
        arch = "X64"
        size = f"""def widths : List Nat := {widths}
def width (i : Nat) := max 1 (widths[i]?.getD 0)"""
        positive = "Nat.le_max_left _ _"
    else:
        arch = "AArch64"
        size = "def width (_ : Nat) := 4"
        positive = "Nat.zero_lt_succ 3"
    return f"""module

public import Encoding{isa}
import Kraken.{arch}.Parser

@[expose] public section
namespace LaceImage
open GenericLace.Native.{isa}
open Kraken.{arch} Kraken.{arch}.Parser

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def code : Program := ⸨prog|
{code}⸩

{size}

@[instance_reducible] def layout : Kraken.WellFormedLayout {program} where
  start := {address:#x}
  instrSize := width
  instrSize_pos _ := {positive}
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

-- The entire linked function in executable memory.
def bytes : List UInt8 := {list(linked)}

theorem encoded : letI := layout; encoding {program} = some bytes := by
  letI := layout
  decide +kernel

end LaceImage
"""


def build(isa: str, actions: Path, out: Path, elf: Path | None = None) -> Path:
    """Bind the FIFO and the supplied model to an existing or newly linked lace function."""
    code = _actions(actions, isa)
    body = quotation(GENERIC / f"Code{isa}.lean", "fixed") + code
    out.mkdir(parents=True, exist_ok=True)
    if elf is None:
        # This ELF contains a callable function. It has no process-startup code.
        asm = out / "lace.s"
        asm.write_text(".text\n.balign 4\n.globl lace\n.hidden lace\n.type lace,%function\n"
                       + body + '.size lace,.-lace\n.section .note.GNU-stack,"",%progbits\n')
        elf = out / "lace"
        target = TARGETS[isa][0] + "-linux-gnu"
        subprocess.run(["clang", f"--target={target}", "-fuse-ld=lld", "-nostdlib",
                        "-static", "-Wl,-e,lace", asm, "-o", elf], check=True)
    bind(isa, elf, out, "lace", body, actions, fifo_actions=code)
    return elf


def bind(isa: str, elf: Path, out: Path, name: str, body: str, actions: Path, *,
         fifo_actions: str | None = None) -> None:
    """Quote the complete SCC routine or the actions appended to the fixed FIFO by Lean."""
    arch, machine = TARGETS[isa]
    target = f"{arch}-linux-gnu"
    _, address, linked = function(elf, machine, name)
    if (isa == "Arm64" and address % 4) or address + len(linked) > 2**64:
        raise ValueError(f"{elf}: invalid {name} placement")
    if not linked or linked != assemble(body, target):
        raise ValueError(f"{elf}: linked {name} does not match the assembled function from {actions}")
    widths = _widths(body, target, linked) if isa == "X64" else []
    module = _module(isa, fifo_actions or body, address, linked, widths, fifo_actions is not None)
    (out / "LaceImage.lean").write_text(module)
