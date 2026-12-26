"""Generate and check a model implementation for the linked interned Lasso."""

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "Assembly"))
import elf
import lace
from library import CACHE, compile_module, parse_task, prepare


def source_root(source):
    # The standalone proofs contain top-level modules with common names
    # such as Input or Heap. Qualify the owner import to keep them distinct.
    return source.parent.parent


def owner(source, model):
    rel = source.relative_to(source_root(source)).with_suffix("")
    module = ".".join(f"«{p}»" for p in rel.parts)
    return f"import {module}\n\nnamespace LassoTarget\n\nabbrev m := {model}\n\nend LassoTarget\n"


def theorem(model, isa):
    cpu, abi = {"X64": ("X64", "SysV"), "Arm64": ("AArch64", "AAPCS64")}[isa]
    text = (HERE / "Target.lean.in").read_text()
    # The x86 encoder checks each width. AArch64 encoding assumes fixed
    # instruction widths independently of the layout in Kraken.
    width = ("  width : ∀ i, i < (SingleImage.code ++ model).length → layout.instrSize i = 4\n"
             if isa == "Arm64" else "")
    return (text.replace("@ARCH@", isa).replace("@CPU@", cpu).replace("@ABI@", abi)
            .replace("@WIDTH@", width))


def init(source, model, task):
    task.mkdir(parents=True)
    (task / "LassoTarget.lean").write_text(owner(source, model))
    (task / "Common.lean").write_text("import LassoTarget\n\n-- Shared model lemmas.\n")
    for isa in lace.ARCH.values():
        sub = task / isa
        sub.mkdir()
        (sub / "Check.lean").write_text(theorem(model, isa))
        (sub / "Actions.s").write_text("// Model code starts at lasso_model. Compute rows on demand.\n")
        (sub / "Proof.lean").write_text("""import Common
import Check
import ProviderBytes

open LassoTarget

-- Define implementation : Implementation, then prove
-- theorem bound : Matches implementation ProviderBytes.address ProviderBytes.bytes := by ...
""")
    cmd = shlex.join(["python3", os.path.relpath(__file__), "check", os.path.relpath(source),
                      model, "--out", str(task)])
    instructions = (HERE / "AGENT.md.in").read_text()
    for key, value in [("MODEL", model), ("SOURCE", os.path.relpath(source)),
                       ("BASE", os.path.relpath(HERE.parent)), ("CHECK", cmd)]:
        instructions = instructions.replace(f"@{key}@", value)
    (task / "AGENT.md").write_text(instructions)


def link(isa, base, actions, out):
    """Keep the proof's checker layout and place the supplied model directly after it."""
    target, machine = elf.TARGETS[isa]
    _, address, checker = elf.function(base / "test", machine, "lasso_single")
    source = out / "linked.s"
    source.write_text((base / "combined.s").read_text() + """
.text
.globl lasso_model
.type lasso_model,%function
lasso_model:
""" + actions.read_text() + "\n.size lasso_model,.-lasso_model\n")
    exe = out / "linked"
    subprocess.run(["clang", f"--target={target}-linux-gnu", "-fuse-ld=lld",
                    "-nostdlib", "-static", f"-Wl,-Ttext={address:#x}", "-Wl,-e,lasso_model",
                    source, "-o", exe], check=True)
    _, pc, prefix = elf.function(exe, machine, "lasso_single")
    _, entry, model = elf.function(exe, machine, "lasso_model")
    if (pc, prefix) != (address, checker) or entry != pc + len(prefix) or not model:
        raise ValueError("expected the original checker followed by nonempty model code")
    (out / "ProviderBytes.lean").write_text(
        f"import SingleImage\n\nnamespace ProviderBytes\n\ndef address : Int64 := {pc:#x}\n"
        f"def bytes : List UInt8 := {list(model)}\n"
        "set_option maxRecDepth 32768 in\nset_option maxHeartbeats 4000000 in\n"
        f"theorem checker : SingleImage.bytes = {list(checker)} := by decide +kernel\n"
        "end ProviderBytes\n")


def check(source, model, task, isa, linked, until):
    base = linked / isa
    if not (base / "OuterBinary.olean").is_file():
        raise ValueError(f"{base} must contain the full Linked/check.py proof build for {isa}")
    sub = task / isa
    target, final = task / "LassoTarget.lean", sub / "Check.lean"
    for path, expected in ((target, owner(source, model)), (final, theorem(model, isa))):
        if path.read_text() != expected:
            raise ValueError(f"{path} differs from the generated target for {model}")
    parent = CACHE / "tasks" / model
    parent.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=isa + "-", dir=parent))
    print(f"Build directory: {out}", flush=True)
    paths = os.pathsep.join([str(out), str(base), str(linked), prepare(isa)])
    compile_module(source, out, paths, root=source_root(source))
    for path in (target, final):
        compile_module(path, out, paths)
    if until == "target":
        print("Checked the theorem statement and generic proof. Model proof still required.")
        return
    link(isa, base, sub / "Actions.s", out)
    compile_module(out / "ProviderBytes.lean", out, paths)
    if until == "image":
        print("Linked the model and extracted its bytes. Model proof still required.")
        return
    verify = out / "Verify.lean"
    verify.write_text((HERE / "Verify.lean.in").read_text())
    for path in (task / "Common.lean", sub / "Proof.lean", verify):
        compile_module(path, out, paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["check"])
    parser.add_argument("source", type=Path)
    parser.add_argument("model")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--arch", choices=lace.ARCH, required=True)
    parser.add_argument("--linked", type=Path, default=os.environ.get("LASSO_BUILD"))
    parser.add_argument("--until", choices=["target", "image", "proof"], default="proof")
    args = parse_task(parser)
    if not args.linked:
        parser.error("set LASSO_BUILD or pass --linked with the directory printed by Linked/check.py")
    check(args.source, args.model, args.out, lace.ARCH[args.arch], args.linked.resolve(), args.until)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"lasso: {error}")
