"""Check the full accepting-cycle proof and the native Rotor witness."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

import cycle

EXAMPLE = cycle.HERE / "Example"
TASK = "Rotor.temporalAssemblyModel"
OFF = {"phase": False, "ready": False}
ON = {"phase": True, "ready": False}


def check(task, arch):
    isa = cycle.lace.ARCH[arch]
    host = sys.platform == "linux" and platform.machine() == cycle.image.TARGETS[isa][0]
    for name in ("Actions.s", "Proof.lean"):
        shutil.copyfile(EXAMPLE / isa / name, task / isa / name)
    cmd = [sys.executable, cycle.HERE / "cycle.py", "check", EXAMPLE / "Rotor.lean",
           TASK, "--out", task, "--arch", arch]
    result = subprocess.run(cmd + (["--run"] if host else []), text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    output = result.stdout
    assert "linked_correct uses" in output, output
    if host:
        results = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
        assert results == [
            {"property": "high", "verdict": "holds", "explored_keys": 6},
            {"property": "readyHigh", "verdict": "fails", "bad": 131104,
             "path": [32, 131112, 131104], "stem": [OFF], "loop": [OFF, OFF, ON]},
        ], results
    print(f"Passed Rotor {arch}", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-cycle-") as tmp:
        task = Path(tmp) / "Rotor"
        cycle.init(EXAMPLE / "Rotor.lean", TASK, task, mode="")
        shutil.copyfile(EXAMPLE / "Common.lean", task / "Common.lean")
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(lambda arch: check(task, arch), cycle.lace.ARCH))
