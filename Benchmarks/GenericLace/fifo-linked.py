"""Extract the full linked checker and model code from both test executables."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "Veil/Core/Tools/Assembly"))
from elf import function


def certificate(directory):
    template = (HERE / "LinkedFifo.lean.in").read_text()
    with (directory / "safe").open("rb") as f:
        machine = int.from_bytes(f.read(20)[18:20], "little")
    isa = {62: "X64", 183: "Arm64"}[machine]
    for name in ("safe", "fault"):
        _, address, code = function(directory / name, machine, "lace")
        if not code or (isa == "Arm64" and address % 4):
            raise ValueError(f"{name}: empty or misaligned checker")
        template = template.replace(f"@{name.upper()}_BYTES@", str(list(code)))
        template = template.replace(f"@{name.upper()}_PC@", hex(address))
    return template.replace("@ISA@", isa)


if __name__ == "__main__":
    directory, output = map(Path, sys.argv[1:])
    output.write_text(certificate(directory))
