"""Compare the native SCC engine and optionally AArch64/QEMU with Warshall reachability."""

import argparse
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from callback import HERE, build_engine, run_recovery_test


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
        source = [HERE / "TestScc.c"]
        exe = build_engine(work, native, source, "sample_edge")
        result = subprocess.check_output([exe, str(args.trials)], text=True)
        print(native, result, end="", flush=True)
        if args.arm_sysroot and native != "Arm64":
            arm = build_engine(work, "Arm64", source, "sample_edge", args.arm_sysroot)
            other = subprocess.check_output([args.qemu, arm, str(args.trials)], text=True)
            print("AArch64/QEMU", other, end="")
            if result != other:
                raise ValueError("the two engines disagree on the number of searches or verdicts")


if __name__ == "__main__":
    main()
