"""Exercise workspace generation from a downstream project without running Lean."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def exercise(project: Path, temporal: bool) -> None:
    source = Path("My project") / ("Input.lean" if temporal else "Common.lean")
    (project / source).parent.mkdir(exist_ok=True)
    (project / source).write_text("module\npublic import Veil\n")
    model = "User.temporalAssemblyModel" if temporal else "User.safety'"
    task = Path("assembly") / (model + ("-interned" if temporal else ""))
    args = ["--temporal"] if temporal else []

    def run(*extra, owner=source, reject=None):
        result = subprocess.run([sys.executable, HERE / "workspace.py", owner, model, *args, *extra],
                                cwd=project, text=True, capture_output=True)
        if reject is not None:
            assert result.returncode and reject in result.stderr, result
        else:
            assert result.returncode == 0, result.stderr
        return result.stdout

    with ThreadPoolExecutor(4) as pool:
        outputs = list(pool.map(lambda _: run(), range(4)))
    assert len(set(outputs)) == 1
    directory = project / task
    target = "LassoTarget.lean" if temporal else "LaceTarget.lean"
    assert (directory / target).read_text().startswith(f"import «My project».«{source.stem}»\n")
    brief = (directory / "AGENT.md").read_text()
    give, *commands = outputs[0].splitlines()
    assert give == f"Give the agent {task}/AGENT.md"
    for cmd, arch in zip(commands, ["x86_64", "arm64"], strict=True):
        python, script, *opts = shlex.split(cmd)
        assert python == "python3" and (project / script).is_file()
        assert opts == ["check", str(source), model, "--out", str(task), "--arch", arch]
    assert commands[0] in brief and ".veil-" not in brief
    if temporal:
        for isa in ("X64", "Arm64"):
            goal = (directory / isa / "Check.lean").read_text()
            assert ("layout.instrSize i = 4" in goal) == (isa == "Arm64")
            assert "linked_correct" in goal and "Start m.restricted p" in goal
            assert "encoding (SingleImage.code ++ impl.model)" in goal
            assert "answer = checkFairInterned m.restricted p" in goal
            assert "Native.Correct m.restricted p answer" in goal
        assert "LASSO_BUILD" in brief and "Outer/README.md" in brief

    edits = ["Common.lean", "Arm64/Actions.s", "X64/Proof.lean"]
    for name in edits:
        (directory / name).write_text("my edits")
    assert run() == outputs[0]
    # Identical parent and stem give the same owner import even from a
    # different source tree. The original task must remain bound to its file.
    other = Path("other") / source
    (project / other).parent.mkdir(parents=True, exist_ok=True)
    (project / other).touch()
    run(owner=other, reject="AGENT.md")
    for name in [target, "X64/Check.lean", "Arm64/Check.lean"]:
        file = directory / name
        original = file.read_text()
        file.write_text("changed")
        run(reject=name)
        assert file.read_text() == "changed"
        file.write_text(original)
    assert all((directory / name).read_text() == "my edits" for name in edits)

    out = Path(".lake") / f"custom proof {model}"
    report = run("--out", out)
    assert report == run("--out", out)
    assert report.splitlines()[1] in (project / out / "AGENT.md").read_text()


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for temporal in (False, True):
            exercise(Path(tmp), temporal)
    print("Lace and Lasso workspace tests passed")
