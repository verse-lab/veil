"""Create or reuse an assembly proof task when Veil elaborates a model."""

import argparse
from contextlib import redirect_stdout
import fcntl
import os
from pathlib import Path
import shlex
import sys
import tempfile

sys.dont_write_bytecode = True
import lace
from library import TEMPORAL, parse_task

sys.path.insert(0, str(TEMPORAL))
from Cycle import cycle


def validate(task: Path, source: Path, model: str, temporal: bool) -> None:
    if task.is_symlink() or not task.is_dir():
        raise ValueError(f"{task} is not a proof task directory")
    tool = cycle if temporal else lace
    target = "LassoTarget.lean" if temporal else "LaceTarget.lean"
    fixed = {target: tool.owner(source, model)}
    if temporal:
        fixed["Witness.lean"] = cycle.decoder()
    for isa in lace.ARCH.values():
        fixed[f"{isa}/Check.lean"] = tool.theorem(model, isa)
    for name, expected in fixed.items():
        file = task / name
        if not file.is_file() or file.read_text() != expected:
            raise ValueError(f"{file} does not match the generated proof target")
    # Different source directories can produce identical Lean import names.
    brief = task / "AGENT.md"
    if not brief.is_file() or f"\nRead `{os.path.relpath(source)}`" not in brief.read_text():
        raise ValueError(f"{brief} does not identify {source}")


def ensure(task: Path, source: Path, model: str, temporal: bool) -> None:
    # Concurrent editors and builds must see either no task or a finished one.
    # Lock the parent so repeated calls leave no lock files in the project.
    task.parent.mkdir(parents=True, exist_ok=True)
    parent = os.open(task.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(parent, fcntl.LOCK_EX)
        if task.exists() or task.is_symlink():
            validate(task, source, model, temporal)
            return
        with tempfile.TemporaryDirectory(dir=task.parent, prefix=".veil-") as tmp:
            staged = Path(tmp) / "task"
            with redirect_stdout(None):
                tool = cycle if temporal else lace
                tool.init(source, model, staged)
            # init embeds the --out path in the verification commands.
            brief = staged / "AGENT.md"
            brief.write_text(brief.read_text().replace(
                "--out " + shlex.quote(str(staged)), "--out " + shlex.quote(str(task))))
            staged.rename(task)
    finally:
        os.close(parent)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("model")
    parser.add_argument("--temporal", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parse_task(parser)
    task = args.out or Path("assembly") / (args.model + ("-scc-product" if args.temporal else ""))
    ensure(task, args.source, args.model, args.temporal)
    script = cycle.__file__ if args.temporal else lace.__file__
    cmd = ["python3", os.path.relpath(script), "check", os.path.relpath(args.source),
           args.model, "--out", str(task)]
    if args.temporal:
        cmd += ["--scc", "--product"]
    print(f"Give the agent {task / 'AGENT.md'}")
    for arch in lace.ARCH:
        print(shlex.join([*cmd, "--arch", arch]))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"workspace: {error}. Existing files left unchanged.")
