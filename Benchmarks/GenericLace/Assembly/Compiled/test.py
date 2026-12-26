"""Run a native Lace bridge probe and compare the linked ELF FIFO to the Lean quotation."""

from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from image import FIFO


def main():
    subprocess.run([sys.executable, HERE / "sync.py", "--check"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "Probe.c"
        exe = Path(tmp) / "probe"
        subprocess.run(["lean", "-R", HERE, "-c", source, HERE / "TestBridge.lean"], check=True)
        with source.open("a") as out:
            for part in ["Bridge.c", "TestArena.c"]:
                out.write("\n" + (HERE / part).read_text())
        subprocess.run(["leanc", "-O2", source, "-o", exe], check=True)
        subprocess.run([exe], check=True)
        if platform.system() == "Linux":
            isa = {"x86_64": "X64", "aarch64": "Arm64"}[platform.machine()]
            arch, machine = FIFO["TARGETS"][isa]
            _, _, actual = FIFO["function"](exe, machine, "veil_lace_fifo")
            quote = FIFO["quotation"](HERE.parents[1] / f"Code{isa}.lean", "fixed")
            if actual != FIFO["assemble"](quote, f"{arch}-linux-gnu"):
                raise ValueError(f"{isa} executable FIFO differs from the Kraken quotation")
            print(f"{isa} executable FIFO matches all {len(actual)} bytes.")


if __name__ == "__main__":
    main()
