"""Find a proved register block in the loaded .text of the native FIFO worker."""

from pathlib import Path
import struct
import subprocess


def _slice(data, offset, size):
    if offset + size > len(data):
        raise ValueError("truncated ELF data")
    return data[offset:offset + size]


def _table(data, fmt, offset, stride, count):
    if stride != struct.calcsize(fmt):
        raise ValueError("unexpected ELF table size")
    return list(struct.iter_unpack(fmt, _slice(data, offset, count * stride)))


def _name(strings, start):
    end = strings.find(b"\0", start)
    if end == -1:
        raise ValueError("invalid ELF string")
    return strings[start:end]


def _sections(image):
    if len(image) < 64 or image[:7] != b"\x7fELF\x02\x01\x01":
        raise ValueError("expected little-endian ELF64")
    hdr = struct.unpack_from("<16sHHIQQQIHHHHHH", image)
    sections = _table(image, "<IIQQQQIIQQ", hdr[6], hdr[11], hdr[12])
    if hdr[13] >= len(sections):
        raise ValueError("invalid ELF section name table")
    names = _slice(image, *sections[hdr[13]][4:6])
    text = [i for i, s in enumerate(sections) if _name(names, s[0]) == b".text"]
    if len(text) != 1 or sections[text[0]][1] != 1 or sections[text[0]][2] & 7 != 6:
        raise ValueError("expected one allocated executable, non-writable .text section")
    return hdr, sections, text[0]


def assemble(body: str, target: str) -> bytes:
    """Independently assemble a Kraken quotation containing plain instructions."""
    obj = subprocess.check_output(
        ["clang", f"--target={target}", "-c", "-x", "assembler", "-", "-o", "-"],
        input=(".text\n" + body + "\n").encode())
    _, sections, text = _sections(obj)
    return _slice(obj, *sections[text][4:6])


def function(path: Path, machine: int, symbol: str):
    """Locate a complete named function in a unique executable load mapping."""
    image = Path(path).read_bytes()
    hdr, sections, text = _sections(image)
    if hdr[1] not in (2, 3) or hdr[2] != machine or hdr[3] != 1 or hdr[8] != 64:
        raise ValueError("expected a linked executable for the selected ISA")
    segments = _table(image, "<IIQQQQQQ", hdr[5], hdr[9], hdr[10])
    matches = []
    for _, kind, _, _, offset, size, link, _, _, stride in sections:
        if kind != 2:  # SHT_SYMTAB
            continue
        if link >= len(sections) or sections[link][1] != 3 or stride != 24 or size % stride:
            raise ValueError("invalid symbol table")
        names = _slice(image, *sections[link][4:6])
        for name, info, _, sec, addr, length in _table(image, "<IBBHQQ", offset, stride, size // stride):
            if sec == text and info & 15 == 2 and _name(names, name) == symbol.encode():
                matches.append((addr, length))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one {symbol} function in .text (use an unstripped ELF)")
    addr, length = matches[0]
    base, offset, size = sections[text][3:6]
    if not base <= addr <= base + size - length:
        raise ValueError(f"{symbol} extends outside .text")
    file_start = offset + addr - base
    # Require both the section and an executable load segment to map the
    # function to the same file bytes. A match in a debug section cannot pass.
    mappings = [(off + addr - va, flags) for kind, flags, off, va, _, span, mem, _ in segments
                if kind == 1 and va <= addr <= va + span - length and span <= mem]
    if mappings != [(file_start, 5)]:
        raise ValueError(f"{symbol} lacks a unique read-execute load mapping")
    body = _slice(image, file_start, length)
    return file_start, addr, body


def check_worker(path: Path, machine: int, code: bytes, *, align=1):
    """Return file offset, virtual address and offset from run_worker in a linked ELF."""
    file_start, addr, body = function(path, machine, "run_worker")
    at = body.find(code)
    if not code or at < 0 or (addr + at) % align or body.find(code, at + 1) != -1:
        raise ValueError("expected one aligned match for the proved instructions inside run_worker")
    return file_start + at, addr + at, at
