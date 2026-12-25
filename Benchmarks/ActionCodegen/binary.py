"""Check linked scalar rule bodies against independent instruction encodings.

This tests the bytes on disk, assuming ordinary unstripped ELF64 files and no
runtime text relocations. The encoding tables and their correspondence to the
Kraken programs are hand-written. The check excludes expand and the C backend.
"""

from pathlib import Path
import struct

_X86_TAIL = (
    b"\x48\xc7\xc2\xff\xff\xff\xff"  # mov -1, %rdx
    b"\x48\x0f\x45\xc2"              # cmovne %rdx, %rax
    b"\xc3"                          # ret
)


def _x86_64(g, v, w, b):
    # REX.W + B8+rd embeds a full little-endian imm64, even for small masks.
    return b"".join((
        b"\x48\xb8", struct.pack("<Q", w),  # movabs w, %rax
        b"\x48\x21\xf8",                    # and %rdi, %rax
        b"\x48\xb9", struct.pack("<Q", b),  # movabs b, %rcx
        b"\x48\x09\xc8",                    # or %rcx, %rax
        b"\x48\xb9", struct.pack("<Q", g),  # movabs g, %rcx
        b"\x48\x21\xf9",                    # and %rdi, %rcx
        b"\x48\xba", struct.pack("<Q", v),  # movabs v, %rdx
        b"\x48\x39\xd1",                    # cmp %rdx, %rcx
        _X86_TAIL,
    ))


def _short_x86_64(g, v, w, b):
    def alu(value, modrm, wide):
        if value < 128:  # Sign-extended imm8
            return bytes((0x48, 0x83, modrm, value))
        return b"\x48" + wide + struct.pack("<I", value)

    return b"".join((
        b"\x48\x89\xf8\x48\x89\xf9",  # mov %rdi, %rax and mov %rdi, %rcx
        alu(w, 0xe0, b"\x25"),        # and w, %rax
        alu(g, 0xe1, b"\x81\xe1"),    # and g, %rcx
        alu(b, 0xc8, b"\x0d"),        # or b, %rax
        alu(v, 0xf9, b"\x81\xf9"),    # cmp v, %rcx
        _X86_TAIL,
    ))


def _aarch64(g, v, w, b):
    words = []
    for rd, value in enumerate((g, v, w, b), 1):
        for hw in range(4):
            op = 0xd2800000 if hw == 0 else 0xf2800000  # MOVZ, then three MOVK
            imm16 = (value >> (16 * hw)) & 0xffff
            words.append(op | (hw << 21) | (imm16 << 5) | rd)
    words.extend((
        0x8a010001,  # and x1, x0, x1
        0x8a030000,  # and x0, x0, x3
        0xaa040000,  # orr x0, x0, x4
        0xeb02003f,  # cmp x1, x2
        0xda9f0000,  # csinv x0, x0, xzr, eq
        0xd65f03c0,  # ret
    ))
    return struct.pack("<22I", *words)


# ELF e_machine, scalar encoding, unsigned literal width.
_TARGETS = {
    "x86_64": (62, _x86_64, 64),
    "short_x86_64": (62, _short_x86_64, 31),
    "aarch64": (183, _aarch64, 64),
}


def _leaves(image, machine):
    """Map rule_N symbols to file offsets using executable PT_LOAD segments."""
    header = struct.Struct("<16sHHIQQQIHHHHHH")
    if len(image) < header.size or image[:7] != b"\x7fELF\x02\x01\x01":
        raise ValueError("Expected a little-endian ELF64 file")
    (_, kind, cpu, _, _, phoff, shoff, _, _, phsize, phnum,
     shsize, shnum, _) = header.unpack_from(image)
    if kind not in (2, 3) or cpu != machine:
        raise ValueError("Expected a linked ELF binary for the selected architecture")

    def table(fmt, start, stride, count):
        end = start + stride * count
        if stride != struct.calcsize(fmt) or end > len(image):
            raise ValueError("Invalid ELF table")
        return struct.iter_unpack(fmt, memoryview(image)[start:end])

    headers = table("<IIQQQQQQ", phoff, phsize, phnum)
    segments = [(offset, addr, size) for typ, flags, offset, addr, _, size, _, _ in headers
                if typ == 1 and flags & 1]  # PT_LOAD with PF_X
    sections = list(table("<IIQQQQIIQQ", shoff, shsize, shnum))
    for _, typ, _, _, start, length, link, _, _, stride in sections:
        if typ != 2:  # SHT_SYMTAB, excluding duplicates from SHT_DYNSYM
            continue
        if link >= shnum or sections[link][1] != 3 or stride != 24 or length % stride:
            raise ValueError("Invalid ELF symbol table")
        pos, count = sections[link][4:6]
        if pos + count > len(image):
            raise ValueError("Truncated ELF string table")
        names = image[pos:pos + count]
        symbols = table("<IBBHQQ", start, stride, length // stride)
        for idx, info, _, section, addr, size in symbols:
            end = names.find(b"\0", idx)
            if end < 0:
                raise ValueError("Invalid ELF symbol name")
            name = names[idx:end]
            if not name.startswith(b"rule_") or not name[5:].isdigit():
                continue
            offsets = [offset + addr - base for offset, base, span in segments
                       if base <= addr and addr + size <= base + span]
            if info != 0x12 or not 0 < section < shnum or len(offsets) != 1:
                raise ValueError(f"Expected a global executable function for {name!r}")
            flags, base, offset, span = sections[section][2:6]
            if (flags & 6 != 6 or not base <= addr <= base + span - size
                    or offset + addr - base != offsets[0]):
                raise ValueError(f"Inconsistent executable section for {name!r}")
            if machine == 183 and addr % 4:
                raise ValueError(f"Unaligned AArch64 symbol {name!r}")
            yield name.decode(), offsets[0], size


def _check(model, arch, image):
    if arch not in _TARGETS:
        raise ValueError(f"Unsupported architecture {arch}")
    machine, encode, bits = _TARGETS[arch]
    expected = {}
    for i, rule in enumerate(model["rules"]):
        values = [rule[k] for k in "gvwb"]
        if any(type(v) is not int or not 0 <= v < 1 << bits for v in values):
            raise ValueError(f"Invalid {bits}-bit literal for rule_{i}")
        expected[f"rule_{i}"] = encode(*values)
    offsets = {}
    for name, pos, size in _leaves(image, machine):
        if name not in expected:
            raise ValueError(f"Unexpected or duplicate function {name}")
        code = expected.pop(name)
        if size != len(code) or pos + size > len(image):
            raise ValueError(f"Wrong size or truncated function {name}")
        for i, byte in enumerate(code):
            actual = image[pos + i]
            if actual != byte:
                raise ValueError(f"{arch} {name}+{i:#x}: expected {byte:02x}, got {actual:02x}")
        offsets[name] = pos
    if expected or not offsets:
        raise ValueError(f"Missing rule symbols: {', '.join(expected) or 'empty model'}")
    return offsets


def check_binary(model: dict, arch: str, binary: Path) -> int:
    """Return the number of checked scalar functions, raising ValueError on mismatch."""
    return len(_check(model, arch, binary.read_bytes()))


def linked_bytes(model, arch, binary):
    """Return the actual symbol contents, in call order, for Lean's byte equations."""
    image = binary.read_bytes()
    offsets = _check(model, arch, image)
    bodies = {name: image[pos:pos + size] for name, pos, size in
              _leaves(image, _TARGETS[arch][0])}
    return [list(bodies[f"rule_{i}"]) for i in range(len(offsets))]


def test_mutation(model: dict, arch: str, binary: Path):
    """Flip a bit in the first literal in memory and require that exact mismatch."""
    image = bytearray(binary.read_bytes())
    offsets = _check(model, arch, image)
    if arch == "short_x86_64":
        # Two MOV instructions, then either 48 83 e0 ib or 48 25 id.
        index = 9 if model["rules"][0]["w"] < 128 else 8
    else:
        index = 2 if arch == "x86_64" else 0
    image[offsets["rule_0"] + index] ^= 32 if arch == "aarch64" else 1
    try:
        _check(model, arch, image)
    except ValueError as exc:
        if str(exc).startswith(f"{arch} rule_0+{index:#x}:"):
            return
        raise
    raise AssertionError("Corrupt rule_0 was accepted")
