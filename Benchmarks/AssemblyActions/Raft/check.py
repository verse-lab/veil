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
SNAPSHOTS = HERE.parents[2] / "Veil/Core/Tools/ModelChecker/Concrete/Assembly/Snapshots"
sys.path.insert(0, str(SNAPSHOTS))
import image
import library
import intern

MODULES = [
    "TimeoutWord", "TimeoutModel", "Rows", "RowsMemory", "RowsModel",
    "NetworkWord", "NetworkModel", "Packets", "PacketsModel",
    "ClientWord", "ClientModel", "Append", "AppendModel",
    "RaftElectionWord", "RaftElectionModel", "Election", "ElectionModel",
    "Vote", "VoteModel", "Replicate", "ReplicateModel", "Commit", "CommitModel",
    "Receive", "ReceiveBatch", "ReceiveModel", "ReceiveEffects", "ReceiveDecode", "Actions",
    "InvariantWord", "InvariantModel", "Validate", "ValidateModel",
    "Initialize", "InitializeModel", "StateWords", "StateModel", "StateInit", "StateStorage", "StateRead", "StateIntern",
    "Gather", "GatherModel", "History", "HistoryModel",
]
ROUTINES = [
    ("raft_local", "Rows"), ("raft_packets", "Packets"), ("raft_append", "Append"),
    ("raft_elect", "Elect"), ("raft_vote", "Vote"), ("raft_replicate", "Replicate"),
    ("raft_commit", "Commit"), ("raft_receive", "Receive"),
    ("raft_validate", "Validate"),
    ("raft_init", "Initialize"),
    ("raft_gather", "Gather"),
    ("raft_history", "History"),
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
    if module == "Validate":
        head, block = proof.split("@BEGIN_TERM@")
        block, tail = block.split("@END_TERM@")
        variants = []
        for term in range(3):
            flags = ", ".join("rfl" if j == term else f"h{j}" for j in range(3))
            variants.append(block.replace("@T@", str(term)).replace("@FLAGS@", flags)
                            .replace("@STEPS@", "2" if term == 0 else "3"))
        proof = head + "".join(variants) + tail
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
    exe = out / "raft"
    units = []
    interner = out / "intern.s"
    interner.write_text(".text\n.balign 4\n.globl lace_intern\n.type lace_intern,%function\n" +
                        intern.body(arch) + ".size lace_intern,.-lace_intern\n" +
                        '.section .note.GNU-stack,"",%progbits\n')
    inputs = [HERE / "Test.c", "-I", SNAPSHOTS, interner]
    for name, module in ROUTINES:
        body, template = routine(arch, module, HERE / arch / f"{name}.s")
        asm = out / f"{name}.s"
        asm.write_text(f".text\n.balign 4\n.globl {name}\n.type {name},%function\n"
                       f"{body}.size {name},.-{name}\n"
                       '.section .note.GNU-stack,"",%progbits\n')
        units.append((name, module, body, template, asm))
        inputs.extend([asm, HERE / f"{module}Test.c"])
    subprocess.run(["clang", *flags, *inputs, "-o", exe], check=True)
    for size in (1, 3, 7, 127, 1021):
        subprocess.run([*([qemu] if cross else []), exe, str(size)], check=True)
    path = os.pathsep.join([str(out), str(root), paths])
    intern.verify(arch, root, paths, exe, out)
    for name, module, body, template, asm in units:
        image.bind(arch, exe, out, name, body, asm)
        # Each quotation gets its own namespace so all call specifications
        # can refer to their actual entry points in this one executable.
        quotation = out / "LaceImage.lean"
        files = {"Image": quotation.read_text(), "Proof": template, "Link": render(arch, module)}
        quotation.unlink()
        for suffix, source in files.items():
            file = out / f"{module}{suffix}.lean"
            file.write_text(source.replace("LaceImage", f"{module}Image"))
            library.compile_module(file, out, path, quiet=suffix != "Link")
    for module in ["Actions", "State", "Interned"]:
        link = out / f"{module}Link.lean"
        link.write_text(render(arch, module))
        library.compile_module(link, out, path)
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
    for module in ["Intern", "InternTable"]:
        library.compile_module(SNAPSHOTS / f"{module}.lean", root, common, quiet=True)
    for module in MODULES:
        library.compile_module(HERE / f"{module}.lean", root, common, quiet=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(verify, arch, root, paths[arch], cross, args.qemu)
                for arch, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
