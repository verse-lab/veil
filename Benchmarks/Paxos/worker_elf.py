"""Find a proved register block in the loaded .text of the native FIFO worker."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Veil/Core/Tools/Assembly"))
from elf import assemble, function


def check_worker(path: Path, machine: int, code: bytes, *, align=1):
    """Return file offset, virtual address and offset from run_worker in a linked ELF."""
    file_start, addr, body = function(path, machine, "run_worker")
    at = body.find(code)
    if not code or at < 0 or (addr + at) % align or body.find(code, at + 1) != -1:
        raise ValueError("expected one aligned match for the proved instructions inside run_worker")
    return file_start + at, addr + at, at
