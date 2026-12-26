"""Create or check a proof task for a Lace safety assembly declaration."""

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

import image
from library import CACHE, GENERIC, compile_module, parse_task, prepare

TEMPLATES = GENERIC / "templates"
ARCH = {"x86_64": "X64", "arm64": "Arm64"}


def source_root(source: Path) -> Path:
    # Preserve the owner's path and relative includes. Qualify names like
    # Common.lean and Proof.lean to avoid shadowing the proof modules.
    reserved = {"LaceTarget", "LaceImage", "Common", "Proof", "Check", "Compare",
                "Veil", "Lean", "Init", "Std"}
    if source.stem in reserved or (GENERIC / source.name).is_file():
        return source.parent.parent
    return source.parent


def owner(source: Path, model: str) -> str:
    """Reference the elaborated declaration. Never duplicate the DSL or parse its terms."""
    rel = source.relative_to(source_root(source)).with_suffix("")
    module = ".".join(f"«{p}»" for p in rel.parts)
    return f"""import {module}
import Decode

namespace LaceTarget

def model := {model}
def roots := ((GenericLace.reference model).initial ()).states

end LaceTarget
"""


def theorem(model: str, isa: str) -> str:
    return (TEMPLATES / "Check.lean.in").read_text().replace("@ISA@", isa).replace("@MODEL@", model)


def init(source: Path, model: str, task: Path) -> None:
    if task.exists():
        raise ValueError(f"{task} exists. Keep your work and use check, or choose another --out.")
    cmd = shlex.join(["python3", os.path.relpath(__file__), "check", os.path.relpath(source),
                      model, "--out", str(task)])
    brief = (TEMPLATES / "AGENT.md.in").read_text()
    brief = (brief.replace("@SOURCE@", os.path.relpath(source)).replace("@MODEL@", model)
             .replace("@EXAMPLE@", os.path.relpath(GENERIC / "Example"))
             .replace("@GENERIC@", os.path.relpath(GENERIC)).replace("@CHECK@", cmd))
    task.mkdir(parents=True)
    (task / "AGENT.md").write_text(brief)
    (task / "LaceTarget.lean").write_text(owner(source, model))
    (task / "Common.lean").write_text((TEMPLATES / "Common.lean.in").read_text())
    proof = (TEMPLATES / "Proof.lean.in").read_text()
    for isa in ARCH.values():
        sub = task / isa
        sub.mkdir()
        (sub / "Check.lean").write_text(theorem(model, isa))
        (sub / "Proof.lean").write_text(proof.replace("@ISA@", isa))
        comment = "#" if isa == "X64" else "//"
        (sub / "Actions.s").write_text(
            f"{comment} Enter at lace_next. Compute one answer and jump to lace_accept. See AGENT.md.\n")
    print(f"Give the agent {task / 'AGENT.md'}\n{cmd} --arch x86_64\n{cmd} --arch arm64")


def check(source: Path, model: str, task: Path, isa: str, until: str,
          elf: Path | None) -> None:
    target = task / "LaceTarget.lean"
    final = task / isa / "Check.lean"
    # The owner selects the model and statement on the command line.
    # An edited submission cannot replace either with an easier target.
    fixed = [(target, owner(source, model)), (final, theorem(model, isa))]
    for path, expected in fixed:
        if path.read_text() != expected:
            raise ValueError(f"{path} differs from the generated target for {model}")
    parent = CACHE / "tasks" / model
    parent.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=isa + "-", dir=parent))
    print(f"Build directory: {out}", flush=True)
    if until not in ("target", "common"):
        elf = image.build(isa, task / isa / "Actions.s", out, elf)
    paths = str(out) + os.pathsep + prepare(isa)
    module = out / "LaceImage.lean"

    def compile(path):
        compile_module(path, out, paths)

    if until == "image":
        compile(module)
        print("Image checked. The model and machine proofs are still required.")
        return
    compile_module(source, out, paths, root=source_root(source), quiet=True)
    compile(target)
    if until == "target":
        return
    compile(task / "Common.lean")
    if until == "common":
        return
    compile(module)
    compile(task / isa / "Proof.lean")
    compile(final)
    # Derive the semantic contract from the exact FIFO proof.
    compare = out / "Compare.lean"
    compare.write_text((GENERIC / "Compare.lean.in").read_text().replace("@ISA@", isa))
    for source_file in (GENERIC / "FifoComplete.lean", GENERIC / "Semantic.lean",
                        GENERIC / "ReferenceSound.lean", compare):
        compile(source_file)
    print(f"Checked linked_correct for {model} on {isa}\n"
          f"Checked binary_correct in {compare}\nELF: {elf}\n"
          f"Layout and bytes: {module}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("init", "check"):
        cmd = commands.add_parser(name)
        cmd.add_argument("source", type=Path, help="Lean file containing the assembly declaration")
        cmd.add_argument("model", help="fully qualified declaration printed by Veil")
        cmd.add_argument("--out", type=Path, help="task directory (default assembly/MODEL)")
    cmd.add_argument("--arch", choices=ARCH, required=True)
    cmd.add_argument("--elf", type=Path, help="check the linked function in this unstripped ELF")
    cmd.add_argument("--until", choices=("target", "common", "image", "proof"), default="proof")
    args = parse_task(parser)
    task = args.out or Path("assembly") / args.model
    if args.command == "init":
        init(args.source, args.model, task)
    else:
        check(args.source, args.model, task, ARCH[args.arch], args.until, args.elf)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"lace: {error}")
