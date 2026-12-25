"""Time the original keptInOrder in a temporary copy of a Lean 4.36 Lace build."""
import json
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile


def instrument(source):
    # There must be a single specialized fold reading the marks in mergeLayer.
    pattern = r"^(\w+ = (\w+Nat_foldTR_loop\w+mergeLayer\w+)\((\w+), .+;)$"
    match, = re.finditer(pattern, source, re.MULTILINE)
    call, function, marks = match.groups()
    definition = source.split(f"LEAN_EXPORT lean_object* {function}(")[-1].split("LEAN_EXPORT")[0]
    if "lean_byte_array_fget(" not in definition:
        raise ValueError("Check the generated fold before timing it")
    probe = f"""
size_t scan_start = lean_unbox(lean_io_mono_nanos_now());
{call}
size_t scan_ns = lean_unbox(lean_io_mono_nanos_now()) - scan_start;
dprintf(2, "MARKS %zu %zu\\n", lean_sarray_size({marks}), scan_ns);
"""
    header = """#include <lean/lean.h>
int dprintf(int, const char*, ...);
lean_object* lean_io_mono_nanos_now(void);
"""
    return header + source[:match.start()] + probe + source[match.end():]


def measure(build):
    # Keep stdin open. The checker interprets EOF as cancellation.
    with (build / "events").open("w") as log, subprocess.Popen(
        [build / "ModelCheckerMain", "4", "20", "1"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log
    ) as proc:
        result = json.load(proc.stdout)
        if proc.wait() or result.get("result") != "no_violation_found":
            raise RuntimeError(result)
    events = (build / "events").read_text()
    scans = re.findall(r"^MARKS (\d+) (\d+)$", events, re.MULTILINE)
    if not scans:
        raise RuntimeError("No calls to the scan in this run")
    elapsed = int(re.findall(r'"elapsedMs":(\d+)', events)[-1])
    scan_ms = sum(int(t) for _, t in scans) / 1e6
    print(result["explored_states"], len(scans), sum(int(i) for i, _ in scans), scan_ms, elapsed)
    return scan_ms, elapsed


def main(folder):
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        code = instrument((folder / "ModelCheckerMain.c").read_text())
        (build / "ModelCheckerMain.c").write_text(code)
        shutil.copyfile(folder / "imports.json", build / "imports.json")
        subprocess.run(["lake", "script", "run", "veilModelCheckBuild", "Case.lean", tmp], check=True)
        measure(build)  # warm up
        print("states calls marks scan_ms checker_ms")
        scans, totals = zip(*(measure(build) for _ in range(5)))
        print("Medians in ms", statistics.median(scans), statistics.median(totals))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
