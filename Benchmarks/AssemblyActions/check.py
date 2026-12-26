"""Build the protocol routines and verify their linked bytes with Lean and Kraken."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

import emit

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "Veil/Core/Tools/Assembly"))
import image
import library

# The logical models and their word specifications are shared across ISAs.
COMMON = {
    "Paxos": [
        "PaxosPrepare", "PaxosResponder", "PaxosPropose", "PaxosChecks",
        "PaxosPrepareSpec", "PaxosResponderSpec", "PaxosProposeSpec", "PaxosChecksSpec",
        "PaxosScan", "PaxosExecution",
    ],
    "Raft": [
        "TimeoutWord", "ClientWord", "InvariantWord", "NetworkWord", "RaftElectionWord",
        "TimeoutModel", "ClientModel", "InvariantModel", "NetworkModel", "RaftElectionModel",
        "RaftExecution",
    ],
}
TEMPLATES = [
    "Paxos/PaxosLink", "Raft/ElectionLink", "Raft/TimeoutLink", "Raft/NetworkLink", "Audit",
]
CASES = [(1, 1, 1, 1, 0), (3, 3, 4, 3, 2), (5, 7, 11, 5, 19), (12, 6, 70, 40, 2**63 - 1)]


def compile_model(model, out, paths):
    for name in COMMON[model]:
        library.compile_module(HERE / model / f"{name}.lean", out, paths, quiet=True)


def render(arch, text):
    cpu, abi = ("X64", "SysV") if arch == "X64" else ("AArch64", "AAPCS64")
    text = text.replace("@ARCH@", arch).replace("@CPU@", cpu).replace("@ABI@", abi)
    for i, reg in enumerate(emit.ARG_REGS[arch]):
        text = text.replace(f"@REG{i}@", reg)
    return text


def build(arch, out, cross):
    """Build one test executable and quote its actual function images."""
    routines = {name: image._actions(HERE / arch / f"{name}.s", arch)
                for name in ("paxos_prepare", "raft_timeout")}
    proofs = [(HERE / "Bounds.lean.in").read_text()]
    for name in emit.PROGRAMS:
        routines[name], proof = emit.emit(arch, name)
        proofs.append(proof)

    asm, exe = out / "actions.s", out / "actions"
    asm.write_text("".join(
        f".text\n.balign 4\n.globl {name}\n.type {name},%function\n{body}.size {name},.-{name}\n"
        for name, body in routines.items()
    ) + '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld"]
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}", "-static"])
    subprocess.run(["clang", *flags, asm, HERE / "Test.c", "-o", exe], check=True)

    # Each invocation of bind checks a complete executable symbol. Combine the
    # resulting declarations into a single Lean module with ten namespaces.
    images = []
    for name, body in routines.items():
        image.bind(arch, exe, out, name, body, asm)
        text = (out / "LaceImage.lean").read_text().replace("LaceImage", emit.module(name))
        images.append(text if not images else text[text.index("namespace "):])
    (out / "Images.lean").write_text("\n".join(images))
    (out / "LaceImage.lean").unlink()
    base = (HERE / arch / "Base.lean.in").read_text()
    imports = "\n".join(f"public import {name}" for name in emit.IMPORTS)
    (out / "GuardProofs.lean").write_text(
        base.replace("@WORD_IMPORTS@", imports).replace("@GUARDS@", "\n".join(proofs)))
    return exe


def check_target(arch, root, paths, cross, qemu):
    out = root / arch
    out.mkdir()
    paths = os.pathsep.join([str(out), str(root), paths])
    exe = build(arch, out, cross)
    for case in CASES:
        print(arch, *case, flush=True)
        subprocess.run([*([qemu] if cross else []), exe, *map(str, case)], check=True)
    for name in ("Images", "GuardProofs"):
        library.compile_module(out / f"{name}.lean", out, paths, quiet=True)
    for name in TEMPLATES:
        source = out / f"{Path(name).name}.lean"
        source.write_text(render(arch, (HERE / f"{name}.lean.in").read_text()))
        library.compile_module(source, out, paths, quiet=name != "Audit")
    print(f"{arch} passed all linked proofs for {exe}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm-sysroot", type=Path, help="also cross-check ARM64 under QEMU")
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    targets = {native: None}
    if args.arm_sysroot and native == "X64":
        targets["Arm64"] = args.arm_sysroot.resolve()

    subprocess.run(["lake", "--log-level=error", "build",
                    "+Examples.TLA.Paxos", "+Examples.TLA.Raft"], check=True)
    paths = {arch: library.prepare(arch) for arch in targets}
    root = Path(tempfile.mkdtemp(prefix="protocols-", dir=library.CACHE))
    print(f"Build directory: {root}", flush=True)
    common_paths = os.pathsep.join([str(root), paths[native]])
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda model: compile_model(model, root, common_paths), COMMON))
        jobs = [pool.submit(check_target, arch, root, paths[arch], cross, args.qemu)
                for arch, cross in targets.items()]
        for job in jobs:
            job.result()


if __name__ == "__main__":
    main()
