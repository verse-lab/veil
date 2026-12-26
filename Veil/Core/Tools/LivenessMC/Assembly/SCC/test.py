"""Check Rotor's linked SCC calls, semantic certificates and completion proofs."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CYCLE = HERE.parent / "Cycle"
EXAMPLE = CYCLE / "Example"
sys.path.insert(0, str(CYCLE))
import cycle
from SCC import workflow

OFF = {"phase": False, "ready": False}
EXPECTED = [
    {"property": "high", "verdict": "holds", "vertices": 4},
    {"property": "readyHigh", "verdict": "fails",
     "stem": [OFF], "loop": [OFF, OFF, {"phase": True, "ready": False}]},
]


def run(task, command, *args, failure=None):
    cmd = [sys.executable, CYCLE / "cycle.py", command, EXAMPLE / "Rotor.lean",
           "Rotor.temporalAssemblyModel", "--out", task, "--scc", *args]
    print(command, *args, flush=True)
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if failure:
        if p.returncode == 0 or failure not in p.stdout:
            raise RuntimeError(f"expected rejection containing '{failure}'\n{p.stdout}")
    elif p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def initialize(folder):
    product = folder / "product"
    run(product, "init", "--product")
    assert "--scc --product" in (product / "AGENT.md").read_text()
    assert "import ProductPlugin" in (product / "Witness.lean").read_text()
    run(product, "check", "--arch", "x86_64", failure="generated shared decoder")
    task = folder / "Rotor"
    run(task, "init")
    shutil.copyfile(EXAMPLE / "Common.lean", task / "Common.lean")
    for isa in cycle.lace.ARCH.values():
        for file in ("Actions.s", "Proof.lean"):
            shutil.copyfile(EXAMPLE / isa / file, task / isa / file)
    path = task / "X64" / "Check.lean"
    original = path.read_text()
    path.write_text("theorem linked_correct : True := trivial\n")
    run(task, "check", "--arch", "x86_64", failure="generated target")
    path.write_text(original)
    return task


def check(task, arch):
    isa = cycle.lace.ARCH[arch]
    target, machine = cycle.image.TARGETS[isa]
    host = sys.platform == "linux" and platform.machine() == target
    args = ["--run", "--prove-run", "16"] if host else []
    output = run(task, "check", "--arch", arch, *args)
    assert "linked_correct uses" in output, output
    out = Path(output.split("Build directory: ")[1].splitlines()[0])
    elf = Path(output.split("ELF: ")[1].splitlines()[0])
    if host:
        results = [json.loads(line) for line in output.splitlines() if line.startswith('{"')]
        assert results == EXPECTED, results
        assert "Checked termination and verdicts" in output, output
    else:
        # The kernel checks the candidate walk on the non-host target too.
        proof = out / "Completed.lean"
        records = [(0, True, []), (1, False, [32, 131112, 131104])]
        proof.write_text(workflow.completion(records, 16))
        paths = str(out) + os.pathsep + cycle.prepare(isa)
        cycle.compile_module(proof, out, paths)
    prefix = cycle.image.assemble((HERE / isa / "Engine.s").read_text(), target + "-linux-gnu")
    _, _, code = cycle.image.function(elf, machine, "lasso_scc")
    assert code.startswith(prefix) and len(code) > len(prefix)
    print(f"Passed Rotor {arch} with {len(prefix)} shared bytes and {len(code)-len(prefix)} model bytes",
          flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-scc-") as tmp:
        task = initialize(Path(tmp))
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(lambda arch: check(task, arch), cycle.lace.ARCH))
