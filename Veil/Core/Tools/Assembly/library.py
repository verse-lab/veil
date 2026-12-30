"""Build the reusable Lean proofs separately from the owner's model and submission."""

import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
GENERIC = HERE.parent / "ModelChecker/Concrete/Assembly"
TEMPORAL = HERE.parent / "LivenessMC/Assembly"
CACHE = Path(".lake/veil-assembly").resolve()
COMMON = (
    "Search Result LaceSpec Contract Engine Link Fifo History Recovery "
    "Specification Arena Seeds ArenaInit Driver Protocol Explore Refine Correspondence Decode"
).split()
ISA_MODULES = ("Code", "Legal", "Driver", "Call", "Encoding")


def parse_task(parser: argparse.ArgumentParser) -> argparse.Namespace:
    """Resolve the owner source and validate the model name used in Lean and in file paths."""
    args = parser.parse_args()
    args.source = args.source.resolve()
    if not args.source.is_file() or args.source.suffix != ".lean" or "»" in str(args.source):
        parser.error("provide a Lean source file")
    if not all(re.fullmatch(r"[^\W\d][\w'?!]*", part) for part in args.model.split(".")):
        parser.error("expected a qualified Lean declaration name")
    return args


def compile_module(source: Path, out: Path, paths: str, *, root=None, quiet=False) -> None:
    print(f"Checking {source.name}", flush=True)
    root = root or source.parent
    obj = out / source.relative_to(root).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    # A proof build needs the captured declarations. Running the default
    # compiled checker again here could also start a nested Lake build.
    cmd = ["lean", "-Dweak.veil.assembly.proofOnly=true", "-Dweak.veil.assembly.workspaceDir=",
           "-R", root, "-o", obj, source]
    result = subprocess.run(cmd, env={**os.environ, "LEAN_PATH": paths},
                            stdout=subprocess.PIPE if quiet else None, stderr=subprocess.STDOUT)
    if result.returncode and quiet:
        sys.stdout.buffer.write(result.stdout)
    result.check_returncode()


def prepare(isa: str) -> str:
    """Only share the fixed proof library. Always re-elaborate the submission."""
    kraken = Path(os.environ.get("KRAKEN_DIR", ".lake/kept-marks/kraken")).resolve()
    setup = HERE / "kraken.sh"
    CACHE.mkdir(parents=True, exist_ok=True)
    with (CACHE / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        subprocess.run(["bash", setup], env={**os.environ, "KRAKEN_DIR": str(kraken)},
                       check=True)
        subprocess.run(["lake", "--log-level=error", "build", "+Veil"], check=True)
        project = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
        common = [GENERIC / f"{m}.lean" for m in COMMON]
        specific = [GENERIC / f"{m}{isa}.lean" for m in ISA_MODULES]
        # Pin the cache to both ISAs so switching targets reuses the common proofs.
        inputs = [setup, Path(__file__), kraken / "lean-toolchain", *common]
        inputs += [GENERIC / f"{m}{arch}.lean" for m in ISA_MODULES for arch in ("X64", "Arm64")]
        digest = hashlib.sha256(subprocess.check_output(["lean", "--version"]))
        for path in inputs:
            digest.update(path.read_bytes())
        for entry in project.split(os.pathsep):
            veil = Path(entry) / "Veil.olean"
            if veil.is_file():
                digest.update(str(veil.stat().st_mtime_ns).encode())
        lib = CACHE / "lib" / digest.hexdigest()[:20]
        lib.mkdir(parents=True, exist_ok=True)
        paths = os.pathsep.join([str(lib), str(kraken / ".lake/build/lib/lean"), project])
        for files, stage in [(common, "common"), (specific, isa)]:
            marker = lib / f"{stage}.ready"
            if marker.exists() and all((lib / f"{p.stem}.olean").exists() for p in files):
                continue
            for src in files:
                compile_module(src, lib, paths, quiet=True)
            marker.touch()
        return paths
