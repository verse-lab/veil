"""Check the packed Lasso CLI and compare the linked engines for two different models."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CYCLE = HERE.parent
sys.path.insert(0, str(CYCLE))
import cycle

FIFO = cycle.image.FIFO
SOURCES = {"Rotor": CYCLE / "Example/Rotor.lean", "Branch": HERE / "Branch/Branch.lean"}
OFF = {"phase": False, "ready": False}
EXPECTED = {
    "Rotor": [
        {"property": "high", "verdict": "holds", "explored_keys": 6},
        {"property": "readyHigh", "verdict": "fails", "bad": 131104, "path": [32, 131112, 131104],
         "stem": [OFF], "loop": [OFF, OFF, {"phase": True, "ready": False}]},
    ],
    "Branch": [
        {"property": "eventuallyBit", "verdict": "fails", "bad": 131104, "path": [32, 131104],
         "stem": [{"bit": False}], "loop": [{"bit": False}, {"bit": False}]},
    ],
}


def run(task, name, command, *args, failure=None):
    cmd = [sys.executable, CYCLE / "cycle.py", command, SOURCES[name],
           f"{name}.temporalAssemblyModel", "--out", task, *args]
    print(name, command, *args, flush=True)
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if failure:
        if p.returncode == 0 or failure not in p.stdout:
            raise RuntimeError(f"expected rejection containing '{failure}'\n{p.stdout}")
    elif p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout


def initialize(folder):
    product = folder / "product"
    run(product, "Rotor", "init", "--product")
    assert "import ProductPlugin" in (product / "Common.lean").read_text()
    assert "ProductPlugin.vertices" in (product / "Witness.lean").read_text()
    assert "--product" in (product / "AGENT.md").read_text()
    run(product, "Rotor", "check", "--arch", "x86_64", failure="generated shared decoder")

    for name in SOURCES:
        task = folder / name
        plugin = HERE / ("Example" if name == "Rotor" else name)
        run(task, name, "init")
        assert "import StatePlugin" in (task / "Witness.lean").read_text()
        assert "import Plugin" in (task / "Common.lean").read_text()
        shutil.copyfile(plugin / "Common.lean", task / "Common.lean")
        for isa in cycle.lace.ARCH.values():
            for file in ("Actions.s", "Proof.lean"):
                shutil.copyfile(plugin / isa / file, task / isa / file)
        for file, text, failure in [
            ("Witness.lean", "def witness := none", "generated shared decoder"),
            ("X64/Check.lean", "theorem linked_correct : True := trivial", "generated target"),
        ]:
            path = task / file
            original = path.read_text()
            path.write_text(text + "\n")
            run(task, name, "check", "--arch", "x86_64", failure=failure)
            path.write_text(original)
    assert (folder / "Rotor/Witness.lean").read_bytes() == (folder / "Branch/Witness.lean").read_bytes()


def emulate(task, name, elf, code):
    """Freestanding Linux smoke test. Compare the relinked function with the checked ELF."""
    executable = task / "smoke"
    driver = r'''
#include "startup.h"
typedef struct { Word code, bad; } Result;
extern Result lace(Word, Word *, Word *, const Word *, Word);
static Word queue[32], marks[65536], roots[] = {112, 32};
void _start(void) {
    Result out = lace(100, queue + 2, marks, roots + !ROTOR, 1 + ROTOR);
    CHECK(out.code == 1 && out.bad == 131104);
    Word parent = marks[out.bad / 8] >> 24;
    if (ROTOR) {
        CHECK(parent == 131112);
        parent = marks[parent / 8] >> 24;
    }
    CHECK(parent == 32 && marks[parent / 8] == 1);
    FINISH(0, "ok\n");
}
'''
    subprocess.run(["clang", "--target=aarch64-linux-gnu", "-fuse-ld=lld", "-nostdlib",
                    "-ffreestanding", "-static", "-O2", "-I", CYCLE.parent / "Emulation",
                    f"-DROTOR={int(name == 'Rotor')}", elf.parent / "lace.s",
                    "-x", "c", "-", "-o", executable], input=driver, text=True, check=True)
    assert FIFO["function"](executable, FIFO["TARGETS"]["Arm64"][1], "lace")[2] == code
    result = subprocess.check_output(["qemu-aarch64", executable], timeout=30)
    assert result == b"ok\n", result


def check(folder, name, arch):
    task = folder / name
    isa = cycle.lace.ARCH[arch]
    target, machine = FIFO["TARGETS"][isa]
    host = sys.platform == "linux" and platform.machine() == target
    result = run(task, name, "check", "--arch", arch, *(["--run"] if host else []))
    if host:
        records = [json.loads(line) for line in result.splitlines() if line.startswith("{")]
        assert records == EXPECTED[name], records
    assert f"Checked linked_correct for {name}.temporalAssemblyModel on {isa}" in result
    prefix = "linked_correct uses #["
    audits = [line[len(prefix):-1] for line in result.splitlines()
              if line.startswith(prefix) and line.endswith("]")]
    assert len(audits) == 1 and set(audits[0].split(", ")) <= {
        "propext", "Classical.choice", "Quot.sound"
    }, audits
    elf = Path(next(line[5:] for line in result.splitlines() if line.startswith("ELF: ")))
    print(f"{name} {isa} checked {elf}", flush=True)
    offset, _, code = FIFO["function"](elf, machine, "lace")
    fifo = FIFO["quotation"](cycle.image.GENERIC / f"Code{isa}.lean", "fixed")
    body = cycle.image._actions(HERE / isa / "Monitor.s", isa)
    shared = FIFO["assemble"](fifo + body, f"{target}-linux-gnu")
    assert code.startswith(shared) and len(code) > len(shared)
    if isa == "Arm64" and not host and shutil.which("qemu-aarch64"):
        emulate(task, name, elf, code)
        print(f"{name} passed AArch64 emulation", flush=True)

    # Flip the first byte of each section independently, preserving the ELF metadata.
    monitor = len(FIFO["assemble"](fifo, f"{target}-linux-gnu"))
    assert 0 < monitor < len(shared)
    for section, start in [("monitor", monitor), ("plugin", len(shared))]:
        external = task / f"{isa}-{section}"
        data = bytearray(elf.read_bytes())
        data[offset + start] ^= 1
        external.write_bytes(data)
        run(task, name, "check", "--arch", arch, "--until", "image", "--elf", external,
            failure="does not match the assembled function")
    return code[:len(shared)], code[len(shared):]


def test(folder):
    initialize(folder)
    with ThreadPoolExecutor(max_workers=2) as pool:
        builds = {(name, arch): pool.submit(check, folder, name, arch)
                  for arch in cycle.lace.ARCH for name in SOURCES}
        for arch in cycle.lace.ARCH:
            rotor, branch = (builds[name, arch].result() for name in SOURCES)
            assert rotor[0] == branch[0] and rotor[1] != branch[1]
            print(f"{arch} shares {len(rotor[0])} bytes across both linked checks "
                  f"with distinct {len(rotor[1])} and {len(branch[1])} byte plugins.", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-packed-") as tmp:
        test(Path(tmp))
