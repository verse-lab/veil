"""Smoke-test three checked AArch64 temporal builds with qemu-aarch64."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[2] / "Assembly"))
import image

MACHINE = image.FIFO["TARGETS"]["Arm64"][1]
INTERNED = {"lasso_next": "LassoImage", "lasso_label": "LabelImage",
            "lasso_dfs": "DfsImage", "lasso_mix": "FairImage"}


def compare(original: Path, executable: Path, symbol: str, module: str) -> None:
    """Relinking changes addresses. Check the entire function body at its new location."""
    _, _, linked = image.FIFO["function"](original, MACHINE, symbol)
    _, _, tested = image.FIFO["function"](executable, MACHINE, symbol)
    proof = original.parent / (module + ".lean")
    prefix = "def bytes : List UInt8 := "
    arrays = [line[len(prefix):] for line in proof.read_text().splitlines() if line.startswith(prefix)]
    if len(arrays) != 1 or not linked or linked != tested or linked != bytes(json.loads(arrays[0])):
        raise ValueError(f"{symbol} differs between {original}, {proof} and the test executable")


def test(name: str, build: Path, out: Path) -> None:
    cycle = name == "cycle"
    symbols = {"lace": "LaceImage"} if cycle else INTERNED
    original = build / ("lace" if cycle else "liblasso.so")
    if not (build / ("Check.olean" if cycle else "Complete.olean")).is_file():
        raise ValueError(f"{build} needs a full {name} proof build")
    executable = out / name
    sources = [HERE / "cycle.c"] if cycle else [HERE / "interned.c", f"-DROTOR={int(name == 'rotor')}"]
    subprocess.run(["clang", "--target=aarch64-linux-gnu", "-fuse-ld=lld", "-nostdlib",
                    "-ffreestanding", "-static", "-O2", "-Wall", "-Wextra", "-Werror",
                    *sources, *(build / (s + ".s") for s in symbols), "-o", executable],
                   cwd=out, check=True)
    for symbol, module in symbols.items():
        compare(original, executable, symbol, module)
    if subprocess.check_output(["qemu-aarch64", executable], cwd=out, timeout=30) != b"ok\n":
        raise ValueError(f"{name} did not finish its tests")
    print(f"{name} passed byte comparisons and execution for {', '.join(symbols)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("pulse", "rotor", "cycle"):
        parser.add_argument("--" + name, required=True, type=Path, help=f"{name} CLI build directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="veil-arm-") as tmp:
        for name, folder in vars(args).items():
            test(name, folder.resolve(), Path(tmp).resolve())


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"emulation: {error}")
