"""Check actual linked SCC calls, semantic certificates and completion proofs."""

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
sys.path.insert(0, str(CYCLE))
sys.path.insert(0, str(CYCLE / "Packed"))
from Packed.test import run, SOURCES, EXPECTED
import cycle
from SCC import workflow


def initialize(folder):
    task = folder / "product"
    run(task, "Rotor", "init", "--scc", "--product")
    assert "--scc --product" in (task / "AGENT.md").read_text()
    assert "import ProductPlugin" in (task / "Witness.lean").read_text()
    run(task, "Rotor", "check", "--scc", "--arch", "x86_64", failure="generated shared decoder")
    for name in SOURCES:
        task = folder / name
        run(task, name, "init", "--scc")
        plugin = CYCLE / "Packed" / ("Example" if name == "Rotor" else name)
        shutil.copyfile(plugin / "Common.lean", task / "Common.lean")
        for isa in cycle.lace.ARCH.values():
            for file in ("Actions.s", "Proof.lean"):
                shutil.copyfile(plugin / isa / file, task / isa / file)
        path = task / "X64" / "Check.lean"
        original = path.read_text()
        path.write_text("theorem linked_correct : True := trivial\n")
        run(task, name, "check", "--scc", "--arch", "x86_64", failure="generated target")
        path.write_text(original)


def check(folder, name, arch):
    isa = cycle.lace.ARCH[arch]
    host = platform.machine() == cycle.image.FIFO["TARGETS"][isa][0]
    slots = 16 if name == "Rotor" else 6
    args = ["--run", "--prove-run", str(slots)] if host else []
    output = run(folder / name, name, "check", "--scc", "--arch", arch, *args)
    assert "linked_correct uses" in output, output
    out = Path(output.split("Build directory: ")[1].splitlines()[0])
    elf = Path(output.split("ELF: ")[1].splitlines()[0])
    expected = []
    records = []
    for index, row in enumerate(EXPECTED[name]):
        record = {k: v for k, v in row.items() if k not in ("path", "explored_keys", "bad")}
        if row["verdict"] == "holds":
            record["vertices"] = 4
        expected.append(record)
        records.append((index, row["verdict"] == "holds", row.get("path", [])))
    if host:
        results = [json.loads(line) for line in output.splitlines() if line.startswith('{"')]
        assert results == expected, results
        assert "Checked termination and verdicts" in output, output
    else:
        # Use the same candidate walks to prove actual machine calls on
        # the non-host target. No execution under the emulator is needed.
        proof = out / "Completed.lean"
        proof.write_text(workflow.completion(records, slots))
        paths = str(out) + os.pathsep + cycle.prepare(isa)
        cycle.compile_module(proof, out, paths)
    prefix = cycle.image.FIFO["assemble"]((HERE / isa / "Engine.s").read_text(),
                                          cycle.image.FIFO["TARGETS"][isa][0] + "-linux-gnu")
    _, _, code = cycle.image.FIFO["function"](elf, cycle.image.FIFO["TARGETS"][isa][1], "lasso_scc")
    assert code.startswith(prefix) and len(code) > len(prefix)
    print(f"Passed {name} {arch} with {len(prefix)} shared bytes and {len(code)-len(prefix)} model bytes",
          flush=True)
    return code[len(prefix):]


def main():
    with tempfile.TemporaryDirectory(prefix="veil-scc-") as tmp:
        folder = Path(tmp)
        initialize(folder)
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = {(name, arch): pool.submit(check, folder, name, arch)
                    for name in SOURCES for arch in cycle.lace.ARCH}
            for arch in cycle.lace.ARCH:
                assert jobs["Rotor", arch].result() != jobs["Branch", arch].result()


if __name__ == "__main__":
    main()
