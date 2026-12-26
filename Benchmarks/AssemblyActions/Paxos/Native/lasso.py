"""Build the native Lasso benchmark or its Paxos differential test on Linux."""

import argparse
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys

import protocol
from elf import TARGETS, function

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
EMIT = ROOT / "Veil/Core/Tools/LivenessMC/Assembly/Interned/Compiled/emit.py"
KERNELS = ("paxos_expand", "paxos_maps", "paxos_insert")


def assembly(arch):
    """Use exactly the three independent kernel bodies linked by the Lace proof."""
    _, routines = protocol.program(arch)
    return "".join(
        f".text\n.balign 4\n.globl {name}\n.type {name},%function\n"
        f"{body}.size {name},.-{name}\n"
        for _, name, body in routines
        if name in KERNELS
    )


def check_kernels(arch, binary, proof_dir):
    reference = proof_dir / (arch + "Full") / "paxos"
    machine = TARGETS[arch][1]
    for name in KERNELS:
        expected = function(reference, machine, name)[2]
        if not expected or function(binary, machine, name)[2] != expected:
            raise ValueError(f"{name} in {binary} differs from {reference}")
        print(f"{arch} {name} matches all {len(expected)} bytes")


def build(main, proof_dir):
    arch = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not arch or sys.platform != "linux":
        sys.exit("Paxos native benchmarks require x86-64 or ARM64 Linux")
    out = ROOT / ".lake/veil-assembly/paxos-lasso"
    work = out / (main + ".build")
    work.mkdir(parents=True, exist_ok=True)

    # Veil's builder takes one compiled Lean module plus the list of native
    # dependencies. Inline the local model and collect runtime imports
    # in module mode, as #temporal_check does, to skip meta initialization.
    entry = HERE / (main + ".lean")
    source = work / (main + ".lean")
    model = (HERE / "LassoModel.lean").read_text()
    body = entry.read_text().replace("import LassoModel\n", model).replace(
        "\ndef main ", "\npublic def main ")
    source.write_text(f"""module
meta import Veil.Frontend.DSL.Module.Util.ForModelChecker
import Lean.Data.Json
{body}

run_cmd do
  let mods ← Lean.Elab.Command.liftCoreM <| Veil.ModelChecker.Compilation.executionImports (← Lean.getEnv)
  IO.FS.writeFile {json.dumps(str(work / "imports.json"))} (Lean.toJson mods).compress
""")
    c = work / "ModelCheckerMain.c"
    subprocess.run(["lake", "env", "lean", "-R", work, "-c", c, source], cwd=ROOT, check=True)
    checker = subprocess.check_output([sys.executable, "-B", EMIT], text=True)
    adapter = (HERE / "Lasso.c").read_text().replace(
        '#include "Expand.h"', (HERE / "Expand.h").read_text())
    with c.open("a") as unit:
        unit.write(checker)
        unit.write(adapter)
        unit.write(f'\n__asm__({json.dumps(assembly(arch))});\n')
    subprocess.run(["lake", "script", "run", "veilModelCheckBuild", entry, work],
                   cwd=ROOT, check=True)
    binary = work / "ModelCheckerMain"
    if proof_dir:
        check_kernels(arch, binary, proof_dir)
    return shutil.copy2(binary, out / main)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", help="build the differential test")
    parser.add_argument("--proof-dir", type=Path, help="compare the Paxos routines to a check.py build")
    args = parser.parse_args()
    print(build("LassoTest" if args.test else "LassoMain", args.proof_dir))
