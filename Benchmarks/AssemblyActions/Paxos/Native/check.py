"""Verify the Paxos action loops against their linked executable bytes."""

import argparse
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "Veil/Core/Tools/Assembly"))
import image
import library
import fused
import support
import protocol

ROUTINES = ["responses", "request", "allowed"]


def build(isa, out, cross):
    routines = {name: image._actions(HERE / isa / f"{name}.s", isa) for name in ROUTINES}
    asm, exe = out / "actions.s", out / "actions"
    asm.write_text("".join(
        f".text\n.balign 4\n.globl paxos_{name}\n.type paxos_{name},%function\n"
        f"{body}.size paxos_{name},.-paxos_{name}\n" for name, body in routines.items()
    ) + '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}", "-static"])
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)

    for name, body in routines.items():
        image.bind(isa, exe, out, "paxos_" + name, body, asm)
        module = name.title() + "Image"
        source = out / "LaceImage.lean"
        (out / f"{module}.lean").write_text(source.read_text().replace("LaceImage", module))
        source.unlink()
    return exe


def render(isa, source):
    import re
    x86 = isa == "X64"
    regs = ("rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "rax") if x86 else tuple(
        f"X{i}" for i in range(9))
    labels = {}
    for name in ROUTINES:
        for i, line in enumerate(image._actions(HERE / isa / f"{name}.s", isa).splitlines()):
            if line.endswith(":"):
                labels[line[:-1]] = str(i)
    for i, reg in enumerate(regs):
        source = source.replace(f"@R{i}@", reg)
    source = source.replace("@ISA@", isa).replace("@CPU@", "X64" if x86 else "AArch64")
    source = source.replace("@ABI@", "SysV" if x86 else "AAPCS64")
    source = re.sub(r"@pc:(\w+)@", lambda m: labels[m[1]], source)
    source = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1] if x86 else m[2], source)
    return source


def verify(isa, root, paths, cross, qemu):
    out = root / isa
    out.mkdir()
    paths = os.pathsep.join([str(out), str(root), paths])
    exe = build(isa, out, cross)
    subprocess.run([*([qemu] if cross else []), exe], check=True)
    for name in ROUTINES:
        library.compile_module(out / f"{name.title()}Image.lean", out, paths, quiet=True)
    for name in ("ResponsesProof", "RequestProof", "ReplyProof", "AllowedProof", "Linked", "Audit"):
        source = out / f"{name}.lean"
        source.write_text(render(isa, (HERE / f"{name}.lean.in").read_text()))
        library.compile_module(source, out, paths, quiet=name != "Audit")
    print(f"{isa} passed linked proofs and audit for {exe}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path, help="also check ARM64 on x86-64 Linux")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    targets = {native: None}
    if args.arm_sysroot and native == "X64":
        targets["Arm64"] = args.arm_sysroot.resolve()
    subprocess.run(["lake", "--log-level=error", "build", "+Examples.TLA.Paxos"], check=True)
    paths = {isa: library.prepare(isa) for isa in targets}
    root = Path(tempfile.mkdtemp(prefix="paxos-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common_paths = os.pathsep.join([str(root), paths[native]])
    for name in ("PaxosPrepare", "PaxosResponder", "PaxosPropose", "PaxosPrepareSpec",
                 "PaxosResponderSpec", "PaxosProposeSpec", "PaxosScan"):
        library.compile_module(HERE.parent / f"{name}.lean", root, common_paths, quiet=True)
    for name in ("Rows", "Responses", "Allowed", "PaxosRows", "Tally", "Quorum", "Batch", "Expand", "Filter", "ExpandMemory", "ExpandStack",
                 "Maps", "MapsModel", "Insert", "InsertModel", "Consistent", "ConsistentModel"):
        library.compile_module(HERE / f"{name}.lean", root, common_paths, quiet=True)
    protocol.prepare(root,common_paths)
    counts = protocol.reference(common_paths)
    for isa, cross in targets.items():
        verify(isa, root, paths[isa], cross, args.qemu)
        exe = protocol.verify(isa,root,paths[isa],cross,args.qemu,counts)
        fused.verify(isa, root, paths[isa], cross, args.qemu, exe)
        support.verify(isa, root, paths[isa], cross, args.qemu, exe)
        protocol.prove(isa,root,paths[isa],exe)


if __name__ == "__main__":
    main()
