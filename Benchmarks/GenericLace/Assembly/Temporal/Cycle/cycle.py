"""Generate and verify a native accepting-cycle search for #temporal_check assembly."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ASSEMBLY = HERE.parents[1]
sys.path.insert(0, str(ASSEMBLY))
import image
import lace
from library import CACHE, compile_module, prepare

sys.path.insert(0, str(HERE.parent))
from SCC import bind as scc_image, workflow

PACKED = HERE / "Packed"
CUSTOM = "--custom-monitor"
PRODUCT = "--product"


def templates(mode):
    return (HERE if mode == CUSTOM else PACKED) / "templates"


def decoder(mode):
    template = (templates(mode) / "Witness.lean.in").read_text()
    if mode == CUSTOM:
        return template
    if mode == PRODUCT:
        module = "ProductPlugin"
        defs = "def good := ProductPlugin.vertices model valid code"
    else:
        module = "StatePlugin"
        defs = ("def good := Plugin.vertices model code\n"
                "def roots := Plugin.initial model code")
    return template.replace("@IMPORT@", module).replace("@DEFS@", defs)


def specification(mode):
    if mode == PRODUCT:
        return """## Prove the Lasso product

Read `@CYCLE@/Packed/ProductPlugin.lean`. Use the product of Veil and the
automaton of the negated property. Supply a closed domain containing the
initial vertices and an injective code on that domain for each property.
Prove all outgoing edges and missing acceptance marks agree with the
product. This includes any fairness, action and enabledness atoms.
The monitor supports up to four required marks."""
    return """## Prove the model and state eventualities

Read `@CYCLE@/Packed/Plugin.lean`. For each property prove it is an
eventuality of a state atom. The edge list is empty when the atom holds.
Otherwise enumerate the constrained system successors, including the
stuttering step for a deadlock. Missing marks are zero. For general
formulas generate a fresh task with `--product`."""


def source_root(source: Path) -> Path:
    if (source.stem in ("Witness", "FifoComplete", "KernelArm64", "KernelX64")
            or (HERE / source.name).is_file() or (PACKED / source.name).is_file()):
        return source.parent.parent
    return lace.source_root(source)


def owner(source: Path, model: str) -> str:
    rel = source.relative_to(source_root(source)).with_suffix("")
    module = ".".join(f"«{p}»" for p in rel.parts)
    return f"""import {module}
import Graph

namespace LassoTarget

def model := {model}

end LassoTarget
"""


def theorem(model: str, isa: str, mode: str, scc=False) -> str:
    directory = workflow.HERE if scc else templates(mode)
    template = (directory / "Check.lean.in").read_text()
    return template.replace("@ISA@", isa).replace("@MODEL@", model)


def init(source: Path, model: str, task: Path, mode: str, scc=False) -> None:
    if task.exists():
        raise ValueError(f"{task} exists. Keep your work and use check, or choose another --out.")
    cmd = shlex.join(["python3", os.path.relpath(__file__), "check", os.path.relpath(source),
                      model, "--out", str(task), *(["--scc"] if scc else []), *([mode] if mode else [])])
    brief = (templates(mode) / "AGENT.md.in").read_text()
    if scc:
        brief = workflow.instructions(brief)
    brief = (brief.replace("@SPEC@", specification(mode)).replace("@MODEL@", model)
             .replace("@SOURCE@", os.path.relpath(source))
             .replace("@CYCLE@", os.path.relpath(HERE)).replace("@CHECK@", cmd)
             .replace("@GENERIC@", os.path.relpath(ASSEMBLY.parent)))
    task.mkdir(parents=True)
    (task / "AGENT.md").write_text(brief)
    (task / "LassoTarget.lean").write_text(owner(source, model))
    common = "Product.lean.in" if mode == PRODUCT else "Common.lean.in"
    (task / "Common.lean").write_text((templates(mode) / common).read_text())
    (task / "Witness.lean").write_text(decoder(mode))
    proof = ((ASSEMBLY if mode == CUSTOM else PACKED) / "templates/Proof.lean.in").read_text()
    entry, resume = ("lace_next", "lace_accept") if mode == CUSTOM else ("lasso_edge", "lasso_resume")
    for isa in lace.ARCH.values():
        sub = task / isa
        sub.mkdir()
        (sub / "Check.lean").write_text(theorem(model, isa, mode, scc))
        (sub / "Proof.lean").write_text(proof.replace("@ISA@", isa))
        comment = "#" if isa == "X64" else "//"
        (sub / "Actions.s").write_text(
            f"{comment} Enter at {entry}. Return one answer at {resume}. See AGENT.md.\n")
    print(f"Give the agent {task / 'AGENT.md'}\n{cmd} --arch x86_64\n{cmd} --arch arm64")


def link(isa: str, actions: Path, out: Path, elf: Path | None, run: bool) -> Path:
    linked = image.build(isa, actions, out, elf)
    if not run:
        return linked
    # Bind the proof to the function at its actual address in the host executable.
    runner = out / "runner"
    subprocess.run(["clang", "-fuse-ld=lld", "-no-pie", "-std=c11", "-O2",
                    HERE / "Runner.c", out / "lace.s", "-o", runner], check=True)
    return image.build(isa, actions, out, runner)


def execute(runner: Path, paths: str) -> None:
    inputs = subprocess.check_output(["lean", "--run", HERE / "Inputs.lean"],
                                     env={**os.environ, "LEAN_PATH": paths}, text=True)
    for index, line in enumerate(inputs.splitlines()):
        name, (max_offset, roots) = json.loads(line)
        record = json.loads(subprocess.check_output(
            [runner, name, str(max_offset), *map(str, roots)], text=True))
        if record["verdict"] == "fails":
            decoded = subprocess.check_output(
                ["lean", "--run", HERE / "DecodeWitness.lean"], text=True,
                env={**os.environ, "LEAN_PATH": paths}, input=json.dumps([index, record["path"]]))
            record.update(json.loads(decoded))
        print(json.dumps(record, separators=(",", ":")), flush=True)


def shared_proofs(out: Path, base: str) -> None:
    """Share only model- and architecture-independent lemmas.

    The base path from prepare() identifies the pinned Lean and Veil build.
    Keep the generated image, kernel instantiated at the linked layout, owner,
    plug-in and complete theorem outside this cache on every check.
    """
    sources = [HERE / f"{n}.lean" for n in ("Monitor", "Omega", "Graph", "Eventually")]
    sources.append(ASSEMBLY / "FifoComplete.lean")
    sources.extend(HERE / f"{n}.lean" for n in ("Path", "TemporalResult", "Correctness"))
    sources.extend(PACKED / f"{n}.lean" for n in (
        "Packed", "Words", "Rows", "Domain", "Refinement", "Recover", "Solution",
        "Plugin", "StatePlugin", "ProductPlugin"))
    digest = hashlib.sha256(base.encode())
    for source in sources:
        digest.update(source.name.encode())
        digest.update(source.read_bytes())
    folder = CACHE / "cycle" / digest.hexdigest()
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        marker = folder / "ready"
        if not marker.exists() or any(not (folder / f"{s.stem}.olean").exists() for s in sources):
            for source in sources:
                compile_module(source, folder, str(folder) + os.pathsep + base)
            marker.touch()
        for source in sources:
            for obj in folder.glob(f"{source.stem}.*"):
                shutil.copyfile(obj, out / obj.name)


def check(source: Path, model: str, task: Path, isa: str, until: str,
          elf: Path | None, run: bool, mode: str, scc=False, prove_run=None) -> None:
    target, final = task / "LassoTarget.lean", task / isa / "Check.lean"
    for path, expected in ((target, owner(source, model)), (final, theorem(model, isa, mode, scc))):
        if path.read_text() != expected:
            raise ValueError(f"{path} differs from the generated target for {model}")
    if mode != CUSTOM and (task / "Witness.lean").read_text() != decoder(mode):
        raise ValueError("Witness.lean differs from the generated shared decoder")
    parent = CACHE / "tasks" / model
    parent.mkdir(parents=True, exist_ok=True)
    variant = "scc" if scc else "cycle" if mode == CUSTOM else "packed"
    out = Path(tempfile.mkdtemp(prefix=f"{variant}-{isa}-", dir=parent))
    print(f"Build directory: {out}", flush=True)
    if until in ("image", "proof"):
        actions = task / isa / "Actions.s"
        if not scc and mode != CUSTOM:
            combined = out / "Provider.s"
            combined.write_text(image._actions(PACKED / isa / "Monitor.s", isa)
                                + image._actions(actions, isa))
            actions = combined
        elf = (scc_image.link if scc else link)(isa, actions, out, elf, run)
    base = prepare(isa)
    paths = str(out) + os.pathsep + base

    def compile(path):
        compile_module(path, out, paths)

    if until == "image":
        compile(out / "LaceImage.lean")
        print("Image checked. The model and machine proofs are still required.")
        return
    if until == "target":
        for name in ("Monitor", "Omega", "Graph"):
            compile(HERE / f"{name}.lean")
    else:
        shared_proofs(out, base)
    compile_module(source, out, paths, root=source_root(source), quiet=True)
    compile(target)
    if until == "target":
        return
    compile(task / "Common.lean")
    compile(task / "Witness.lean")
    if until == "common":
        return
    compile(out / "LaceImage.lean")
    if scc:
        workflow.compile_generic(compile, out, isa)
        compile(workflow.HERE / "SccCertificate.lean")
        compile(workflow.HERE / "SccSearch.lean")
    else:
        compile(HERE / f"Cycle{isa}.lean")
        if mode != CUSTOM:
            compile(PACKED / isa / f"Kernel{isa}.lean")
    compile(task / isa / "Proof.lean")
    compile(final)
    print(f"Checked linked_correct for {model} on {isa}\nELF: {elf}\n"
          f"Layout and bytes: {out / 'LaceImage.lean'}", flush=True)
    if run and scc:
        workflow.execute(elf, paths, prove_run, compile)
    elif run:
        execute(elf, paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("init", "check"):
        cmd = commands.add_parser(name)
        cmd.add_argument("source", type=Path, help="Lean file containing #temporal_check assembly")
        cmd.add_argument("model", help="fully qualified model declaration printed by Veil")
        cmd.add_argument("--out", type=Path, help="task directory under assembly/ by default")
        cmd.add_argument("--scc", action="store_true", help="use linear-space Tarjan SCC search")
        mode = cmd.add_mutually_exclusive_group()
        mode.add_argument(PRODUCT, dest="mode", action="store_const", const=PRODUCT, default="",
                          help="use the full TGBA product instead of the state eventuality interface")
        mode.add_argument(CUSTOM, dest="mode", action="store_const", const=CUSTOM,
                          help="supply a custom monitor and witness decoder")
    cmd.add_argument("--arch", choices=lace.ARCH, required=True)
    cmd.add_argument("--until", choices=("target", "common", "image", "proof"), default="proof")
    group = cmd.add_mutually_exclusive_group()
    group.add_argument("--elf", type=Path, help="check lace or lasso_scc in this unstripped ELF")
    group.add_argument("--run", action="store_true", help="verify and execute the Linux host binary")
    cmd.add_argument("--prove-run", type=int, metavar="SLOTS",
                     help="also prove completion in Lean for a small --scc --run with SLOTS nodes")
    args = parser.parse_args()
    source = args.source.resolve()
    if not source.is_file() or source.suffix != ".lean" or "»" in str(source):
        parser.error("provide a Lean source file")
    if not all(re.fullmatch(r"[^\W\d][\w'?!]*", part) for part in args.model.split(".")):
        parser.error("expected a qualified Lean declaration name such as Rotor.temporalAssemblyModel")
    suffix = {CUSTOM: "cycle", PRODUCT: "product", "": "packed"}[args.mode]
    if args.scc:
        if args.mode == CUSTOM:
            parser.error("--scc uses the standard edge interface and cannot use --custom-monitor")
        suffix = "scc-product" if args.mode == PRODUCT else "scc"
    task = args.out or Path("assembly") / f"{args.model}-{suffix}"
    if args.command == "init":
        init(source, args.model, task, args.mode, args.scc)
        return
    isa = lace.ARCH[args.arch]
    if args.prove_run is not None and not (args.scc and args.run and 1 <= args.prove_run <= 4096):
        parser.error("--prove-run requires --scc --run and 1 to 4096 slots")
    if args.run:
        if args.until != "proof":
            parser.error("--run requires a full check")
        if sys.platform != "linux" or platform.machine() != image.FIFO["TARGETS"][isa][0]:
            parser.error("--run requires the Linux host architecture")
    check(source, args.model, task, isa, args.until, args.elf, args.run, args.mode,
          args.scc, args.prove_run)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"cycle: {error}")
