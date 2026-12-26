"""Check both linked Rotor searches, native paths, and rejection of altered proofs or bytes."""

import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

import cycle

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE / "Example"
MODEL = "Rotor.temporalAssemblyModel"
FIFO = cycle.image.FIFO


def test(folder: Path) -> None:
    task = folder / "cycle task"
    source = EXAMPLE / "Rotor.lean"

    def run(command, *args, failure=None):
        cmd = [sys.executable, HERE / "cycle.py", command, source, MODEL, "--out", task, "--custom-monitor", *args]
        print(command, *args, flush=True)
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if failure is not None:
            if p.returncode == 0 or failure not in p.stdout:
                raise RuntimeError(f"expected rejection containing '{failure}'\n{p.stdout}")
        elif p.returncode:
            raise RuntimeError(p.stdout)
        return p.stdout

    run("init")
    run("init", failure="exists")
    assert MODEL in (task / "LassoTarget.lean").read_text()
    assert "cycle.py check" in (task / "AGENT.md").read_text()
    common = task / "Common.lean"
    shutil.copyfile(EXAMPLE / "Common.lean", common)
    witness = task / "Witness.lean"
    shutil.copyfile(EXAMPLE / "Witness.lean", witness)
    for arch, isa in cycle.lace.ARCH.items():
        for name in ("Actions.s", "Proof.lean"):
            shutil.copyfile(EXAMPLE / isa / name, task / isa / name)
        args = ["--arch", arch]
        target, machine = FIFO["TARGETS"][isa]
        if platform.machine() == target and sys.platform == "linux":
            run("check", *args, "--until", "image", "--run", failure="requires a full check")
            result = run("check", *args, "--run")
            records = [json.loads(line) for line in result.splitlines() if line.startswith("{")]
            off = {"phase": False, "ready": False}
            assert records == [
                {"property": "high", "verdict": "holds", "explored_keys": 3},
                {"property": "readyHigh", "verdict": "fails", "bad": 200, "path": [8, 88, 200],
                 "stem": [off], "loop": [off, off, {"phase": True, "ready": False}]}
            ], records
        else:
            run("check", *args, "--run", failure="host architecture")
            result = run("check", *args)
        assert f"Checked linked_correct for {MODEL} on {isa}" in result
        assert "linked_correct uses #[" in result
        elf = Path(next(line[5:] for line in result.splitlines() if line.startswith("ELF: ")))
        assert (elf.parent / "LaceImage.lean").is_file()
        offset, _, code = FIFO["function"](elf, machine, "lace")
        assert code

        # Check a copy, then change a byte in the linked function, preserving its symbol.
        external = folder / f"{isa}-external"
        shutil.copyfile(elf, external)
        run("check", *args, "--until", "image", "--elf", external)
        data = bytearray(external.read_bytes())
        data[offset] ^= 1
        external.write_bytes(data)
        run("check", *args, "--until", "image", "--elf", external, failure="does not match")

    # Selecting the wrong gate changes which infinite runs violate the property.
    original = common.read_text()
    changed = original.replace("name == `high || ready", "name == `readyHigh || ready")
    assert changed != original
    common.write_text(changed)
    run("check", "--arch", "x86_64", "--until", "common", failure="Common.lean:")
    common.write_text(original)
    # A true failure verdict alone is insufficient. An empty
    # loop in the report must invalidate the counterexample proof.
    original = witness.read_text()
    changed = original.replace("some ([low], [low, low, high])", "some ([low], [])")
    assert changed != original
    witness.write_text(changed)
    run("check", "--arch", "x86_64", "--until", "common", failure="Witness.lean:")
    witness.write_text(original)
    (task / "X64/Check.lean").write_text("theorem linked_correct : True := trivial\n")
    run("check", "--arch", "x86_64", failure="differs from the generated target")
    print("Both linked cycle proofs and all rejection checks passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-cycle-") as tmp:
        test(Path(tmp))
