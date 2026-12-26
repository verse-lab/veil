"""Exercise both linked interned proofs, the native runner, and negative cases."""

import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ASSEMBLY = HERE.parents[2] / "Assembly"
sys.path.insert(0, str(ASSEMBLY))
import image

# These records come from the original interned checker, including its
# chosen loop rotation and repeated first vertex.
OFF = {"phase": False, "ready": False}
EXPECTED = {
    "Pulse": [
        {"property": "eventuallyFair", "verdict": "holds", "explored_states": 2},
        {"property": "eventuallyBit", "verdict": "fails", "stem": [{"bit": False}],
         "loop": [{"bit": False}, {"bit": False}]}],
    "Rotor": [
        {"property": "high", "verdict": "holds", "explored_states": 4},
        {"property": "readyHigh", "verdict": "fails", "stem": [OFF],
         "loop": [OFF, OFF, {"phase": True, "ready": False}]}],
}


def check_streett_masks(elf: Path) -> None:
    # Pulse's one-region scan happens to see equal masks. Exercise both
    # operations on distinct masks and also the two arbitrary-width paths.
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    subprocess.run(["lean", f"--load-dynlib={elf}", "--stdin"], check=True, text=True,
                   env={**os.environ, "LEAN_PATH": str(elf.parent) + os.pathsep + paths},
                   input="""import DfsBridge
import FairScan
open GenericLasso.Interned
#eval show IO Unit from do
  unless nativeMix 10 5 3 == 12 &&
      FairScan.foldEdge nativeMix 3 6 1 43 == (2, 5) &&
      FairScan.foldEdge nativeMix 63 1 0 (2^64) == (0, 2) &&
      FairScan.foldEdge nativeMix 64 1 1 (2^65) == (0, 3) do
    throw <| IO.userError "Incorrect Streett mask or overflow fallback"
""")


def test(folder: Path, name: str, arch: str) -> None:
    isa = {"x86_64": "X64", "arm64": "Arm64"}[arch]
    source = HERE.parent / "Example/Pulse.lean" if name == "Pulse" else (
        HERE.parent / "Cycle/Example/Rotor.lean")
    example = source.parent if name == "Pulse" else HERE / "Rotor"
    model = f"{name}.temporalAssemblyModel"
    task = folder / f"{name} {arch}"

    def run(*extra, failure=None, command="check"):
        cmd = [sys.executable, ASSEMBLY / "lace.py", command, source, model,
               "--temporal", "--interned", "--out", task]
        if command == "check":
            cmd += ["--arch", arch, *extra]
        print(name, arch, command, *extra, flush=True)
        p = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if failure is not None:
            if p.returncode == 0 or failure not in p.stdout:
                raise RuntimeError(f"expected rejection containing '{failure}'\n{p.stdout}")
        elif p.returncode:
            raise RuntimeError(p.stdout)
        return p.stdout

    run(command="init")
    for path in ["Common.lean", "Predicates.lean", f"{isa}/Proof.lean", f"{isa}/LabelProof.lean",
                 f"{isa}/Actions.s", f"{isa}/Labels.s"]:
        shutil.copyfile(example / path, task / path)
    host = image.FIFO["TARGETS"][isa][0] == platform.machine()
    result = run("--run") if host else run()
    assert f"Checked interned_correct for {model} on {isa}" in result
    assert "interned_correct uses #[" in result
    if host:
        records = [json.loads(s) for s in result.splitlines() if s.startswith("{")]
        assert records == EXPECTED[name], records

    elf = Path(next(s[5:] for s in result.splitlines() if s.startswith("ELF: ")))
    print("Checked", elf, flush=True)
    if host:
        check_streett_masks(elf)
    for symbol in ("lasso_next", "lasso_label", "lasso_dfs", "lasso_mix"):
        start, _, data = image.FIFO["function"](elf, image.FIFO["TARGETS"][isa][1], symbol)
        assert data
        mutated = bytearray(elf.read_bytes())
        mutated[start] ^= 1
        altered = folder / "altered"
        altered.write_bytes(mutated)
        run("--until", "image", "--elf", altered, failure="does not match")
    (task / isa / "Complete.lean").write_text("theorem interned_correct : True := trivial\n")
    run(failure="differs from the generated target")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-interned-") as tmp:
        for name in EXPECTED:
            for arch in ("x86_64", "arm64"):
                test(Path(tmp), name, arch)
        print("All interned workflow tests passed.")
