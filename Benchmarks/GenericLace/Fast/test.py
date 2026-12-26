"""Verify the Flip register walker. By default also compare it with FIFO and compiled Lean."""

import argparse
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "Veil/Core/Tools/Assembly"))
import image
import lace
from elf import TARGETS
from library import CACHE, GENERIC, compile_module, prepare

EXAMPLE = GENERIC / "Example"
MODEL = "Flip.assemblyModel"


def compile_host(out: Path, asm: Path) -> Path:
    # As in Scale, compile the existing decoder and the exact owner source
    # in the same unit. These experimental files live outside Lake's graph.
    scale = runpy.run_path(str(HERE.parent / "Scale" / "run.py"))
    decoder = "\n".join(scale["support"]())
    edge = (HERE / "Edge.lean").read_text()
    edge = edge.removeprefix("import Flip\n")
    model = (EXAMPLE / "Flip.lean").read_text().removeprefix("import Veil")
    driver = (HERE / "Reference.lean.in").read_text()
    src = out / "Reference.lean"
    src.write_text(driver.replace("-- INSERT DECODER", decoder).replace("-- INSERT MODEL", model)
                   .replace("-- INSERT EDGE", edge))
    main = out / "ModelCheckerMain.c"
    proc = subprocess.run(["lake", "env", "lean", "-Dweak.veil.assembly.proofOnly=true",
                           "-Dweak.veil.assembly.workspaceDir=", "-R", out, "-c", main, src],
                          env={**os.environ, "FLIP_IMPORTS": str(out / "imports.json")},
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        sys.stdout.buffer.write(proc.stdout)
        proc.check_returncode()
    with main.open("a") as c:
        c.write((HERE / "Bench.c").read_text())
        code = asm.read_text() + (out / "lace.s").read_text() + "\n.text\n"
        c.write("__asm__(" + json.dumps(code) + ");\n")
    subprocess.run(["lake", "script", "run", "veilModelCheckBuild", src, out], check=True)
    return out / "ModelCheckerMain"


def link(isa: str, out: Path, host: bool, proof_only: bool) -> Path:
    arch, _ = TARGETS[isa]
    target = f"{arch}-linux-gnu"
    # Generate the same FIFO and model-specific code as lace.py.
    actions = EXAMPLE / isa / "Actions.s"
    if not proof_only:
        image.build(isa, actions, out)
    walk = HERE / isa / "Walk.s"
    body = "lace_fast:\n" + image._actions(walk, isa)
    asm = out / "fast.s"
    asm.write_text(".text\n.balign 4\n.globl lace_fast\n.hidden lace_fast\n"
                   ".type lace_fast,%function\n" + body +
                   '.size lace_fast,.-lace_fast\n.section .note.GNU-stack,"",%progbits\n')
    if host and not proof_only:
        elf = compile_host(out, asm)
    else:
        elf = out / "flip"
        objects = [asm] if proof_only else [asm, out / "lace.s"]
        subprocess.run(["clang", f"--target={target}", "-fuse-ld=lld", "-nostdlib", "-static",
                        "-Wl,-e,lace_fast", *objects, "-o", elf], check=True)

    if not proof_only:
        image.build(isa, actions, out, elf)
    # Use the standalone layout (no FIFO prefix) for the walker.
    image.bind(isa, elf, out, "lace_fast", "FastImage", body, body, walk, temporal=True)
    return elf


def check(isa: str, proof_only: bool, exact: bool) -> None:
    base = CACHE / "tasks" / MODEL
    base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=f"register-{isa}-", dir=base))
    host = sys.platform == "linux" and platform.machine() == TARGETS[isa][0]
    paths = str(out) + os.pathsep + prepare(isa)
    elf = link(isa, out, host, proof_only)
    print(f"{isa} ELF: {elf}", flush=True)
    source = EXAMPLE / "Flip.lean"
    for src in [source, GENERIC / "Semantic.lean", HERE / "Edge.lean", HERE / "Walk.lean",
                out / "FastImage.lean", HERE / isa / "FastProof.lean"]:
        compile_module(src, out, paths, quiet=src == source)
    if not proof_only or exact:
        (out / "LaceTarget.lean").write_text(lace.owner(source, MODEL, False))
        compile_module(out / "LaceTarget.lean", out, paths)
        compile_module(EXAMPLE / "Common.lean", out, paths)
    if not proof_only:
        (out / "Check.lean").write_text(lace.theorem(MODEL, isa, False))
        for src in [out / "LaceImage.lean", EXAMPLE / isa / "Proof.lean", out / "Check.lean"]:
            compile_module(src, out, paths, quiet=src.name == "Proof.lean")
        comparison = out / "Compare.lean"
        comparison.write_text((GENERIC / "Compare.lean.in").read_text().replace("@ISA@", isa))
        for src in [GENERIC / "FifoComplete.lean", GENERIC / "ReferenceSound.lean", comparison]:
            compile_module(src, out, paths)
    if exact:
        # Flip additionally admits a schedule-specific proof. This extra
        # comparison is independent of the optimized checker's contract.
        extra = out / "Exact.lean"
        extra.write_text((HERE / "Exact.lean.in").read_text().replace("@ISA@", isa))
        compile_module(extra, out, paths)
    if host and not proof_only:
        subprocess.run([elf], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=lace.ARCH, help="check only this architecture")
    parser.add_argument("--proof-only", action="store_true",
                        help="link the standalone walker and skip the FIFO and benchmark")
    parser.add_argument("--exact", action="store_true",
                        help="also prove the register walker agrees exactly with sequential Lace")
    args = parser.parse_args()
    for arch, isa in lace.ARCH.items():
        if not args.arch or arch == args.arch:
            check(isa, args.proof_only, args.exact)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"flip: {error}")
