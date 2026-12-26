"""Link a model routine with or without the generic FIFO, and bind Kraken to the ELF bytes."""

from pathlib import Path
import re
import subprocess

from elf import TARGETS, assemble, function, quotation
from library import GENERIC

FIFO = {"TARGETS": TARGETS, "assemble": assemble, "function": function, "quotation": quotation}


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
    measured = FIFO["assemble"](marked, target)
    if measured[:-len(lines)] != linked:
        raise ValueError("instruction widths do not correspond to the linked x86-64 code")
    return list(measured[-len(lines):])


def _module(isa: str, code: str, address: int, linked: bytes, widths: list[int],
            temporal: bool = False, *, module: str | None = None) -> str:
    module = module or ("LassoImage" if temporal else "LaceImage")
    program = "code" if temporal else "(prog code)"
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
namespace {module}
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

end {module}
"""


def build(isa: str, actions: Path, out: Path, elf: Path | None = None, *,
          temporal: bool = False, bridge: Path | None = None) -> Path:
    """Generate an image module. Typecheck it to verify the layout and encoding."""
    arch, machine = FIFO["TARGETS"][isa]
    target = f"{arch}-linux-gnu"
    name = "lasso_next" if temporal else "lace"
    module = "LassoImage" if temporal else "LaceImage"
    code = _actions(actions, isa)
    if temporal:
        code = body = f"{name}:\n" + code
    else:
        body = FIFO["quotation"](GENERIC / f"Code{isa}.lean", "fixed") + code
    out.mkdir(parents=True, exist_ok=True)
    asm = out / f"{name}.s"
    asm.write_text(f".text\n.balign 4\n.globl {name}\n.hidden {name}\n.type {name},%function\n"
                   + body + f'.size {name},.-{name}\n.section .note.GNU-stack,"",%progbits\n')
    if bridge:
        # Use the same library for byte extraction, the proof and the native run.
        elf = out / "liblasso_next.so"
        c = out / "LassoBridge.c"
        subprocess.run(["lean", "-R", bridge.parent, "-o", out / "LassoBridge.olean",
                        "-c", c, bridge], check=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        subprocess.run(["clang", "-fuse-ld=lld", "-fPIC", "-shared", "-O2",
                        "-I", prefix / "include", c, asm, "-o", elf], check=True)
    elif elf is None:
        # This ELF contains a callable function. It has no process-startup code.
        elf = out / name
        subprocess.run(["clang", f"--target={target}", "-fuse-ld=lld", "-nostdlib",
                        "-static", f"-Wl,-e,{name}", asm, "-o", elf], check=True)
    bind(isa, elf, out, name, module, code, body, actions, temporal)
    return elf


def bind(isa: str, elf: Path, out: Path, name: str, module: str, code: str,
         body: str, actions: Path, temporal: bool) -> None:
    """Bind the quotation to a named function at its linked address."""
    arch, machine = FIFO["TARGETS"][isa]
    target = f"{arch}-linux-gnu"
    _, address, linked = FIFO["function"](elf, machine, name)
    if (isa == "Arm64" and address % 4) or address + len(linked) > 2**64:
        raise ValueError(f"{elf}: invalid {name} placement")
    if not linked or linked != FIFO["assemble"](body, target):
        raise ValueError(f"{elf}: linked {name} does not match the assembled function from {actions}")
    widths = _widths(body, target, linked) if isa == "X64" else []
    (out / f"{module}.lean").write_text(_module(isa, code, address, linked, widths,
                                             temporal, module=module))
