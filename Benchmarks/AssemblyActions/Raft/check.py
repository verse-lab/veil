"""Verify the Raft actions against their own linked test executable."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tempfile

import receive

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "Veil/Core/Tools/Assembly"))
import image
import library

MODULES = [
    "TimeoutWord", "TimeoutModel", "Rows", "RowsMemory", "RowsModel",
    "NetworkWord", "NetworkModel", "Packets", "PacketsModel",
    "ClientWord", "ClientModel", "Append", "AppendModel",
    "RaftElectionWord", "RaftElectionModel", "Election", "ElectionModel",
    "Vote", "VoteModel", "Replicate", "ReplicateModel", "Commit", "CommitModel",
    "Receive", "ReceiveModel", "ReceiveEffects", "ReceiveDecode",
]
ROUTINES = [
    ("raft_local", "Rows"), ("raft_packets", "Packets"), ("raft_append", "Append"),
    ("raft_elect", "Elect"), ("raft_vote", "Vote"), ("raft_replicate", "Replicate"),
    ("raft_commit", "Commit"), ("raft_receive", "Receive"),
]


def specialize(arch, template):
    target = ("X64", "SysV", "rsi", "rdx", "rcx", "r8", "r9") if arch == "X64" else (
        "AArch64", "AAPCS64", "X1", "X2", "X3", "X4", "X5")
    result = template.replace("@ARCH@", arch)
    result = re.sub(r"@\{(.*?)\|(.*?)\}@", lambda m: m[1 if arch == "X64" else 2], result)
    result = result.replace("@REG0@", "rdi" if arch == "X64" else "X0")
    for name, value in zip(["CPU", "ABI", "REG1", "REG2", "REG3", "REG4", "REG5"], target):
        result = result.replace(f"@{name}@", value)
    return result


def render(arch, module):
    return specialize(arch, (HERE / f"{module}Link.lean.in").read_text())


def routine(arch, module, source):
    if module == "Receive":
        body = receive.procedure(arch)
        proof = specialize(arch, receive.proof(arch))
    else:
        body = image._actions(source, arch)
        shared = HERE / f"{module}Proof.lean.in"
        proof = specialize(arch, shared.read_text()) if shared.exists() else (source.parent / shared.name).read_text()
    if "@LOOKUP@" in proof:
        body += image._actions(source.parent / "Lookup.s", arch)
        proof = proof.replace("@LOOKUP@", (source.parent / "Lookup.lean.in").read_text())
    lines = body.splitlines()
    proof = re.sub(r"@pc:([a-zA-Z0-9_]+)@", lambda m: str(lines.index(m[1] + ":")), proof)
    return body, proof


def verify(arch, root, paths, cross, qemu):
    out = root / arch
    out.mkdir()
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}", "-static"])
    for name, module in ROUTINES:
        src = HERE / arch / f"{name}.s"
        body, template = routine(arch, module, src)
        asm, exe = out / f"{name}.s", out / name
        asm.write_text(f".text\n.balign 4\n.globl {name}\n.type {name},%function\n"
                       f"{body}.size {name},.-{name}\n"
                       '.section .note.GNU-stack,"",%progbits\n')
        subprocess.run(["clang", *flags, asm, HERE / f"{module}Test.c", "-o", exe], check=True)
        for size in (1, 3, 7, 127, 1021):
            subprocess.run([*([qemu] if cross else []), exe, str(size)], check=True)
        proof = out / module
        proof.mkdir()
        image.bind(arch, exe, proof, name, body, asm)
        path = os.pathsep.join([str(proof), str(root), paths])
        (proof / f"{module}Proof.lean").write_text(template)
        (proof / f"{module}Link.lean").write_text(render(arch, module))
        for unit in ["LaceImage", f"{module}Proof", f"{module}Link"]:
            library.compile_module(proof / f"{unit}.lean", proof, path, quiet=not unit.endswith("Link"))
        print(f"Verified {exe}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path, help="also cross-check ARM64 under QEMU")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    targets = {native: None}
    if native == "X64" and args.arm_sysroot:
        targets["Arm64"] = args.arm_sysroot.resolve()
    subprocess.run(["lake", "--log-level=error", "build", "+Examples.TLA.Raft"], check=True)
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="raft-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common = os.pathsep.join([str(root), paths[native]])
    for module in MODULES:
        library.compile_module(HERE / f"{module}.lean", root, common, quiet=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, arch, root, paths[arch], cross, args.qemu)
                for arch, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
