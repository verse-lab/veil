"""Build and exercise Linux Paxos + interned Lasso without a Lean runtime.

The binary accepts the same five arguments as Run.c. To cross-test ARM64
on an x86-64 host, supply --arm-sysroot DIR --qemu /path/to/qemu-aarch64.
DIR contains usr/aarch64-linux-gnu and usr/lib/gcc-cross/aarch64-linux-gnu.
"""

import argparse
import json
from pathlib import Path
import platform
import subprocess
import sys

import lasso
import protocol
from elf import TARGETS, function

HERE = Path(__file__).resolve().parent
INTERNED = lasso.ROOT / "Veil/Core/Tools/LivenessMC/Assembly/Interned"
sys.path.insert(0, str(INTERNED / "Compiled"))
import emit


def build(arch, out, cross, proof_dir, lasso_proof_dir, test, filtered):
    out.mkdir(parents=True, exist_ok=True)
    checker, model, binary = out / "checker.s", out / "model.s", out / "lasso"
    checker.write_text(emit.assembly(arch))
    # One verified snapshot interner for both the Lace and Lasso benchmarks.
    _, name, body = protocol.dispatch.interner(arch)
    model.write_text(lasso.assembly(arch) +
                     f".text\n.balign 4\n.globl {name}\n.type {name},%function\n"
                     f"{body}.size {name},.-{name}\n"
                     '.section .note.GNU-stack,"",%progbits\n')
    flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld",
             "-I", INTERNED, "-I", protocol.dispatch.HERE]
    if filtered:
        flags.append("-DPAXOS_FILTER=1")
    if cross:
        flags.extend(["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                      f"--gcc-toolchain={cross / 'usr'}", "-static"])
    compile_cmd = ["clang", *flags, HERE / "Standalone.c", checker, model]
    subprocess.run([*compile_cmd, "-o", binary], check=True)
    if test:
        subprocess.run([*compile_cmd, "-DPAXOS_TEST_BAD_ROOT", "-o", out / "bad-root"], check=True)
    if proof_dir:
        lasso.check_kernels(arch, binary, proof_dir)
        reference = proof_dir / (arch + "Full") / "paxos"
        machine = TARGETS[arch][1]
        expected = function(reference, machine, name)[2]
        if not expected or function(binary, machine, name)[2] != expected:
            raise ValueError(f"{name} in {binary} differs from {reference}")
        print(f"{arch} {name} matches all {len(expected)} bytes")
    if lasso_proof_dir:
        lasso.check_lasso(arch, binary, lasso_proof_dir)
    print(binary, flush=True)
    return binary


def exercise(binary, prefix, full):
    # Counts of model transitions before deadlock stuttering, independently
    # enumerated from Examples.TLA.Paxos by LassoTest.lean.
    cmd = [*prefix, binary]
    cases = [(1, 1, 0, 5, 5), (2, 2, 0, 13, 23), (3, 2, 0, 73, 253),
             (4, 2, 0, 177, 769), (5, 1, 0, 545, 3201), (3, 2, 1, 3921, 17210)]
    if full:
        cases.append((3, 3, 2, 362361, 1858215))
    for a, v, n, states, transitions in cases:
        args = [str(a), str(v), str(n), str(states), "300" if states > 10000 else "8"]
        report = json.loads(subprocess.check_output([*cmd, *args], text=True))
        if (report["result"] != "no_violation_found" or report["explored_states"] != states
                or report["transitions"] != transitions):
            raise ValueError(f"Unexpected result at {args}: {report}")
        print(a, v, n, json.dumps(report), flush=True)
    for cap, mib, expected in [("1", "8", "State capacity exhausted"),
                               ("10000", "1", "Snapshot arena exhausted")]:
        result = subprocess.run([*cmd, "3", "2", "1", cap, mib], capture_output=True, text=True)
        if result.returncode != 2 or expected not in result.stderr:
            raise ValueError(f"Expected {expected}, got {result}")
    result = subprocess.run([*prefix, binary.with_name("bad-root"), "3", "2", "1", "10000", "8"],
                            capture_output=True, text=True)
    if result.returncode != 2 or "Paxos TypeOK violated" not in result.stderr:
        raise ValueError(f"Expected a TypeOK violation, got {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=lasso.ROOT / ".lake/veil-assembly/paxos-standalone")
    parser.add_argument("--arm-sysroot", type=Path, help="also cross-compile ARM64 from x86-64")
    parser.add_argument("--qemu", default="qemu-aarch64")
    parser.add_argument("--proof-dir", type=Path, help="Paxos check.py build directory")
    parser.add_argument("--lasso-proof-dir", type=Path, help="Lasso Linked/check.py build directory")
    parser.add_argument("--test", action="store_true", help="check the small LassoTest cases and limits")
    parser.add_argument("--full", action="store_true", help="also check the 362,361-state benchmark")
    parser.add_argument("--filtered", action="store_true", help="use trusted C Phase 2a filtering")
    args = parser.parse_args()
    if args.filtered:
        args.out = args.out / "filtered"
    native = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not native or sys.platform != "linux":
        parser.error("requires x86-64 or ARM64 Linux")
    targets = {native: None}
    if native == "X64" and args.arm_sysroot:
        targets["Arm64"] = args.arm_sysroot.resolve()
    for arch, cross in targets.items():
        test = args.test or args.full
        binary = build(arch, args.out / arch, cross, args.proof_dir, args.lasso_proof_dir, test, args.filtered)
        if test:
            exercise(binary, [args.qemu] if cross else [], args.full)


if __name__ == "__main__":
    main()
