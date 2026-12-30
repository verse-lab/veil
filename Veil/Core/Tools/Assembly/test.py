"""End-to-end regression for the generated task, both ELF targets and the proof audit."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from library import GENERIC, HERE

EXAMPLE = GENERIC / "Example"
MODEL = "Flip.assemblyModel"


def test(folder: Path) -> None:
    # Exercise a common module name, a path containing spaces, and an arbitrary
    # output directory. Neither the certifier nor the template hardcodes Flip.
    source = folder / "Common.lean"
    shutil.copyfile(EXAMPLE / "Flip.lean", source)
    task = folder / "new task"

    def run(command, *args, failure=None):
        cmd = [sys.executable, HERE / "lace.py", command, source, MODEL, "--out", task, *args]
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
    assert MODEL in (task / "AGENT.md").read_text()
    run("check", "--arch", "x86_64", failure="missing action code")
    run("check", "--arch", "x86_64", "--until", "common", failure="Common.lean:")
    shutil.copyfile(EXAMPLE / "Common.lean", task / "Common.lean")
    for arch, isa in [("x86_64", "X64"), ("arm64", "Arm64")]:
        sub = task / isa
        for name in ("Actions.s", "Proof.lean"):
            shutil.copyfile(EXAMPLE / isa / name, sub / name)
        args = ["--arch", arch]
        result = run("check", *args)
        assert f"Checked linked_correct for {MODEL} on {isa}" in result
        assert "linked_correct uses #[" in result
        assert "reference_and_fifo uses #[" in result
        assert "binary_correct uses #[" in result
        assert "Checked binary_correct in " in result
        elf = Path(next(line[5:] for line in result.splitlines() if line.startswith("ELF: ")))
        assert elf.is_file()
        run("check", *args, "--until", "image", "--elf", elf)
        actions = sub / "Actions.s"
        original = actions.read_text()
        actions.write_text(original.replace("16", "8"))
        run("check", *args, "--elf", elf, failure="does not match")
        actions.write_text(original)

    proof = task / "X64/Proof.lean"
    proof.write_text(proof.read_text().split(":= by", 1)[0] + ":= by sorry\nend Submission\n")
    run("check", "--arch", "x86_64", failure="Unexpected axioms in linked_correct")
    (task / "X64/Check.lean").write_text("theorem linked_correct : True := trivial\n")
    run("check", "--arch", "x86_64", failure="differs from the generated target")
    print("Both linked proofs and all rejection checks passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-lace-") as tmp:
        test(Path(tmp))
