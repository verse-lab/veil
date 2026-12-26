"""Assemble the Lean quotations, inspect each linked routine and run its C tests."""

import argparse
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "Paxos"))
from worker_elf import assemble, function

TARGETS = {"X64": ("x86_64", 62), "Arm64": ("aarch64", 183)}


def quotation(path, name):
    pattern = rf"^def {name}\s*:\s*Program\s*:=\s*⸨prog\|([^⸩]*)⸩"
    matches = re.findall(pattern, path.read_text(), re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"{path}: expected one program quotation for {name}")
    return matches[0].strip() + "\n"


def build(isa, out):
    out.mkdir(parents=True, exist_ok=True)
    trace = out / "deep.words"
    trace.unlink(missing_ok=True)
    arch, machine = TARGETS[isa]
    target = f"{arch}-linux-gnu"
    cc = ["clang", f"--target={target}", "-fuse-ld=lld",
          "-O2", "-std=c11", "-Wall", "-Wextra", "-Werror"]
    runner = []
    if arch == platform.machine():
        cc.append("-no-pie")
    else:
        if root := os.environ.get("SYSROOT"):
            cc.extend([f"--sysroot={root}", f"--gcc-toolchain={root}/usr"])
        cc.append("-static")  # Implies -no-pie and needs no target loader.
        emulator = os.environ.get(f"QEMU_{arch.upper()}") or shutil.which(f"qemu-{arch}")
        if not emulator:
            print(f"No qemu-{arch} found, skipping execution", file=sys.stderr)
        runner = [emulator] if emulator else None

    fixed = quotation(HERE / f"Code{isa}.lean", "fixed")
    provider = HERE / f"Example{isa}.lean"
    prefix = quotation(provider, "faultPrefix")
    code = quotation(provider, "exampleCode")
    for name in ("safe", "fault"):
        fault = name == "fault"
        body = fixed + (prefix if fault else "") + code
        asm, exe = out / f"{name}.s", out / name
        asm.write_text(".text\n.balign 4\n.globl lace\n.hidden lace\n.type lace,%function\n"
                       + body + '.size lace,.-lace\n.section .note.GNU-stack,"",%progbits\n')
        subprocess.run([*cc, f"-DFAULT={int(fault)}", HERE / "fifo-run.c", asm,
                        "-o", exe], check=True)
        _, address, linked = function(exe, machine, "lace")
        if not linked or address % 4 or linked != assemble(body, target):
            raise ValueError(f"{exe}: linked lace does not match the assembled quotation")
        print(f"{isa} {name} lace at {address:#x}, {len(linked)} bytes", flush=True)
        if runner is not None:
            subprocess.run([*runner, exe], check=True, timeout=30)
            if fault:
                trace.write_bytes(subprocess.check_output([*runner, exe, "--deep"], timeout=30))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=TARGETS)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    build(args.isa, args.out.resolve())
