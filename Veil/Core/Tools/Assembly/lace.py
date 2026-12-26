"""Create or check a proof task for a safety or temporal assembly declaration."""

import argparse
import os
import platform
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

import image
import interned
from library import CACHE, COMMON, GENERIC, HERE, ISA_MODULES, TEMPORAL, compile_module, prepare

ARCH = {"x86_64": "X64", "arm64": "Arm64"}


def source_root(source: Path) -> Path:
    # Preserve the owner's path and relative includes. Qualify names like
    # Common.lean and Proof.lean to avoid shadowing the proof modules.
    reserved = {"LaceTarget", "LaceImage", "Common", "Proof", "Check", "Veil", "Lean", "Init", "Std"}
    reserved.update({"Semantic", "FifoComplete", "ReferenceSound", "Compare"})
    reserved.update({"Lasso", "LassoImage", "LassoTarget", "Actions", "LassoBridge", "Run",
                     "ReturnX64", "ReturnArm64"})
    reserved.update(interned.SHARED + interned.IMAGES)
    reserved.update({"Blocks", "Mix", "Complete", "LabelProof", "Predicates", "DfsBridge",
                     "RunInterned"})
    reserved.update(m for _, modules in COMMON for m in modules)
    reserved.update(f"{m}{isa}" for m in ISA_MODULES for isa in ARCH.values())
    return source.parent.parent if source.stem in reserved else source.parent


def owner(source: Path, model: str, temporal: bool) -> str:
    """Reference the elaborated declaration. Never duplicate the DSL or parse its terms."""
    rel = source.relative_to(source_root(source)).with_suffix("")
    module = ".".join(f"«{p}»" for p in rel.parts)
    if temporal:
        return f"""import {module}
import Actions

namespace LassoTarget

def model := {model}

end LassoTarget
"""
    return f"""import {module}
import Decode

namespace LaceTarget

def model := {model}
def roots := ((GenericLace.reference model).initial ()).states

end LaceTarget
"""


def theorem(model: str, isa: str, temporal: bool) -> str:
    templates = (TEMPORAL if temporal else GENERIC) / "templates"
    return (templates / "Check.lean.in").read_text().replace("@ISA@", isa).replace("@MODEL@", model)


def init(source: Path, model: str, task: Path, temporal: bool, use_dfs: bool = False) -> None:
    base = TEMPORAL if temporal else GENERIC
    templates = base / "templates"
    target = "LassoTarget.lean" if temporal else "LaceTarget.lean"
    if task.exists():
        raise ValueError(f"{task} exists. Keep your work and use check, or choose another --out.")
    cmd = shlex.join(["python3", os.path.relpath(__file__), "check", os.path.relpath(source),
                      model, "--out", str(task)])
    if temporal:
        cmd += " --temporal"
    if use_dfs:
        cmd += " --interned"
    brief = (templates / "AGENT.md.in").read_text()
    if temporal:
        extra = (interned.TEMPLATES / "Instructions.md.in").read_text() if use_dfs else ""
        brief = brief.replace("@INTERNED@", extra)
    brief = (brief.replace("@SOURCE@", os.path.relpath(source)).replace("@MODEL@", model)
             .replace("@EXAMPLE@", os.path.relpath(base / "Example"))
             .replace("@GENERIC@", os.path.relpath(GENERIC))
             .replace("@TEMPORAL@", os.path.relpath(TEMPORAL)).replace("@CHECK@", cmd))
    task.mkdir(parents=True)
    (task / "AGENT.md").write_text(brief)
    (task / target).write_text(owner(source, model, temporal))
    (task / "Common.lean").write_text((templates / "Common.lean.in").read_text())
    if use_dfs:
        (task / "Predicates.lean").write_text(
            (interned.TEMPLATES / "Predicates.lean.in").read_text())
    for isa in ARCH.values():
        sub = task / isa
        sub.mkdir()
        (sub / "Check.lean").write_text(theorem(model, isa, temporal))
        proof = (templates / "Proof.lean.in").read_text().replace("@ISA@", isa)
        (sub / "Proof.lean").write_text(proof)
        comment = "#" if isa == "X64" else "//"
        hint = ("Supply the body of lasso_next including ret." if temporal else
                "Enter at lace_next. Compute one answer and jump to lace_accept.")
        (sub / "Actions.s").write_text(f"{comment} {hint} See AGENT.md.\n")
        if use_dfs:
            interned.init(task, model, isa)
    print(f"Give the agent {task / 'AGENT.md'}\n{cmd} --arch x86_64\n{cmd} --arch arm64")


def check(source: Path, model: str, task: Path, isa: str, until: str,
          elf: Path | None, temporal: bool, run: bool, use_dfs: bool = False) -> None:
    target = task / ("LassoTarget.lean" if temporal else "LaceTarget.lean")
    final = task / isa / "Check.lean"
    module = "LassoImage.lean" if temporal else "LaceImage.lean"
    # The owner selects the model and statement on the command line.
    # An edited submission cannot replace either with an easier target.
    fixed = [(target, owner(source, model, temporal)), (final, theorem(model, isa, temporal))]
    if use_dfs:
        fixed.append((task / isa / "Complete.lean", interned.theorem(model, isa)))
    elif temporal and (task / isa / "Complete.lean").exists():
        raise ValueError("use --interned to check the complete interned DFS task")
    for path, expected in fixed:
        if path.read_text() != expected:
            raise ValueError(f"{path} differs from the generated target for {model}")
    parent = CACHE / "tasks" / model
    parent.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=isa + "-", dir=parent))
    print(f"Build directory: {out}", flush=True)
    if until not in ("target", "common"):
        if use_dfs:
            elf = interned.link(isa, task, out, elf, run)
        else:
            elf = image.build(isa, task / isa / "Actions.s", out, elf, temporal=temporal,
                              bridge=TEMPORAL / "LassoBridge.lean" if run else None)
    paths = prepare(isa)
    paths = str(out) + os.pathsep + paths

    def compile(path):
        compile_module(path, out, paths)

    if until == "image":
        for name in (interned.IMAGES if use_dfs else (Path(module).stem,)):
            compile(out / (name + ".lean"))
        print("Image checked. The model and machine proofs are still required.")
        return
    compile_module(source, out, paths, root=source_root(source), quiet=True)
    if temporal:
        compile(TEMPORAL / "Actions.lean")
    compile(target)
    if until == "target":
        return
    compile(task / "Common.lean")
    if use_dfs:
        for name in interned.SHARED:
            compile(interned.HERE / (name + ".lean"))
        compile(task / "Predicates.lean")
    if until == "common":
        return
    compile(out / module)
    if temporal:
        compile(TEMPORAL / f"Return{isa}.lean")
    compile(task / isa / "Proof.lean")
    compile(final)
    if not temporal:
        # Derive the semantic contract from the exact FIFO proof, with
        # no additional obligations on the model provider.
        compare = out / "Compare.lean"
        compare.write_text((GENERIC / "Compare.lean.in").read_text().replace("@ISA@", isa))
        for source_file in (GENERIC / "FifoComplete.lean", GENERIC / "Semantic.lean",
                            GENERIC / "ReferenceSound.lean", compare):
            compile(source_file)
    if use_dfs:
        for name in interned.IMAGES[1:]:
            compile(out / (name + ".lean"))
        for name in ("Blocks", "Mix"):
            compile(interned.HERE / isa / (name + ".lean"))
        compile(task / isa / "LabelProof.lean")
        compile(task / isa / "Complete.lean")
        print(f"Checked interned_correct for {model} on {isa}", flush=True)
    print(f"Checked linked_correct for {model} on {isa}\nELF: {elf}\n"
          f"Layout and bytes: {out / module}", flush=True)
    if run:
        runner = interned.HERE / "RunInterned.lean" if use_dfs else TEMPORAL / "Run.lean"
        subprocess.run(["lean", f"--load-dynlib={elf}", "--run", runner],
                       env={**os.environ, "LEAN_PATH": paths}, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("init", "check"):
        cmd = commands.add_parser(name)
        cmd.add_argument("source", type=Path, help="Lean file containing the assembly declaration")
        cmd.add_argument("model", help="fully qualified declaration printed by Veil")
        cmd.add_argument("--temporal", action="store_true", help="use #temporal_check assembly")
        cmd.add_argument("--interned", action="store_true",
                         help="also check the DFS loop, Streett scan and property masks")
        cmd.add_argument("--out", type=Path, help="task directory (default assembly/MODEL)")
    cmd.add_argument("--arch", choices=ARCH, required=True)
    cmd.add_argument("--elf", type=Path, help="check the linked function in this unstripped ELF")
    cmd.add_argument("--run", action="store_true",
                     help="after checking a temporal task, run Lasso with the verified host callback")
    cmd.add_argument("--until", choices=("target", "common", "image", "proof"), default="proof")
    args = parser.parse_args()
    args.source = args.source.resolve()
    if not args.source.is_file() or args.source.suffix != ".lean" or "»" in str(args.source):
        parser.error("provide a Lean source file")
    if not all(re.fullmatch(r"[^\W\d][\w'?!]*", part) for part in args.model.split(".")):
        parser.error("expected a qualified Lean declaration name such as Flip.assemblyModel")
    if args.interned and not args.temporal:
        parser.error("--interned requires --temporal")
    task = args.out or Path("assembly") / (args.model + ("-interned" if args.interned else ""))
    if args.command == "init":
        init(args.source, args.model, task, args.temporal, args.interned)
    else:
        if args.run:
            if not args.temporal or args.until != "proof" or args.elf:
                parser.error("--run requires a full --temporal check without --elf")
            if platform.machine() != image.FIFO["TARGETS"][ARCH[args.arch]][0]:
                parser.error("--run requires the host architecture")
        check(args.source, args.model, task, ARCH[args.arch], args.until, args.elf,
              args.temporal, args.run, args.interned)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"lace: {error}")
