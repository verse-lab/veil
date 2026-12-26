"""Compare the native SCC engine and optionally AArch64/QEMU with Warshall reachability."""

import argparse
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FLAGS = ["-O3", "-Wall", "-Wextra", "-Werror"]


def run_recovery_test(work):
    test = work / "TestRecover"
    subprocess.run(["clang", *FLAGS, HERE / "TestRecover.c", "-o", test], check=True)
    subprocess.run([test], check=True)


def build_engine(work, arch, cross=None):
    asm = work / f"{arch}.s"
    stub = (HERE / arch / "Callback.s").read_text().replace("CALLBACK", "sample_edge")
    # Scope the function symbol to the generic code verified by verify_engine.py.
    asm.write_text(".text\n.globl lasso_scc\n.type lasso_scc, %function\n"
                   + (HERE / arch / "Engine.s").read_text()
                   + "\n.size lasso_scc, lasso_edge - lasso_scc\n" + stub)
    exe = work / arch
    opts = []
    if cross:
        opts = ["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                f"--gcc-toolchain={cross / 'usr'}", "-static", "-fuse-ld=lld"]
    subprocess.run(["clang", *opts, *FLAGS, asm, HERE / "TestScc.c", "-o", exe], check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=3000)
    parser.add_argument("--arm-sysroot", type=Path)
    parser.add_argument("--qemu", default="qemu-aarch64")
    args = parser.parse_args()
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or platform.system() != "Linux":
        parser.error("requires x86-64 or AArch64 Linux")
    if not 1 <= args.trials <= 10000000:
        parser.error("expected a positive trial count up to 10000000")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        run_recovery_test(work)
        exe = build_engine(work, native)
        result = subprocess.check_output([exe, str(args.trials)], text=True)
        print(native, result, end="", flush=True)
        if args.arm_sysroot and native != "Arm64":
            arm = build_engine(work, "Arm64", args.arm_sysroot)
            other = subprocess.check_output([args.qemu, arm, str(args.trials)], text=True)
            print("AArch64/QEMU", other, end="")
            if result != other:
                raise ValueError("the two engines disagree on the number of searches or verdicts")


if __name__ == "__main__":
    main()
