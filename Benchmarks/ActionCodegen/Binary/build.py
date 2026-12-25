"""Link and smoke-test the two Linux executables for the threshold proof."""

import argparse
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import tempfile


LINKER = """
ENTRY(_start)
PHDRS { code PT_LOAD FILEHDR PHDRS FLAGS(5); }
SECTIONS {
  . = 0x400000 + SIZEOF_HEADERS;
  .text : { *(.text) } :code
  /DISCARD/ : { *(.comment) *(.note*) }
  ASSERT(lace == 0x400078, "unexpected padding before lace")
}
"""

HERE = Path(__file__).resolve().parent

# The submitted checker is the half-open interval [lace, _start).
CHECKER = {
    "x86_64": """
  xorl %eax, %eax
  movabsq $3, %rcx
  cmpq %rcx, %rdi
  cmovae %rcx, %rax
  ret
""",
    "aarch64": """
  movz x1, #3
  movk x1, #0, lsl #16
  movk x1, #0, lsl #32
  movk x1, #0, lsl #48
  cmp x0, x1
  csel x0, x1, xzr, cs
  ret
""",
}

# The Linux harness is outside the checker proof. Read one word and return
# one word, with a nonzero exit status on a short read or write.
HARNESS = {
    "x86_64": """
  subq $16, %rsp
  xorl %eax, %eax
  xorl %edi, %edi
  movq %rsp, %rsi
  movl $8, %edx
  syscall
  cmpq $8, %rax
  jne .Lfail
  movq (%rsp), %rdi
  call lace
  movq %rax, (%rsp)
  movl $1, %eax
  movl $1, %edi
  movq %rsp, %rsi
  movl $8, %edx
  syscall
  cmpq $8, %rax
  jne .Lfail
  xorl %edi, %edi
  jmp .Lexit
.Lfail:
  movl $1, %edi
.Lexit:
  movl $60, %eax
  syscall
""",
    "aarch64": """
  sub sp, sp, #16
  mov x0, #0
  mov x1, sp
  mov x2, #8
  mov x8, #63
  svc #0
  cmp x0, #8
  b.ne .Lfail
  ldr x0, [sp]
  bl lace
  str x0, [sp]
  mov x0, #1
  mov x1, sp
  mov x2, #8
  mov x8, #64
  svc #0
  cmp x0, #8
  b.ne .Lfail
  mov x0, #0
  b .Lexit
.Lfail:
  mov x0, #1
.Lexit:
  mov x8, #93
  svc #0
""",
}


def check_layout(arch, binary):
    image = binary.read_bytes()
    cpu, size = {"x86_64": (62, 20), "aarch64": (183, 28)}[arch]
    header = struct.unpack_from("<16sHHIQQQIHHHHHH", image)
    start = 0x400000 + 120 + size
    if (header[0][:7] != b"\x7fELF\x02\x01\x01" or header[1:6] != (2, cpu, 1, start, 64)
            or header[8:11] != (64, 56, 1)):
        raise ValueError(f"{arch}: unexpected ELF header")
    segment = struct.unpack_from("<IIQQQQQQ", image, 64)
    length = segment[5]
    if (segment != (1, 5, 0, 0x400000, 0x400000, length, length, 4096)
            or not 120 + size < length <= len(image) < 1536):
        raise ValueError(f"{arch}: unexpected load segment or file size")


def smoke(arch, binary):
    runner = [] if platform.machine() == arch else [f"qemu-{arch}"]
    for value in (0, 1, 2, 3, 4, 1 << 63, (1 << 64) - 1):
        output = subprocess.check_output([*runner, binary], input=struct.pack("<Q", value), timeout=10)
        if output != struct.pack("<Q", 3 if value >= 3 else 0):
            raise ValueError(f"{arch}: unexpected output {output.hex()} on input {value}")


def example(directory, arch, binary):
    """Package the two existing test proofs as an independent submission."""
    isa = {"x86_64": "X64", "aarch64": "Arm64"}[arch]
    fixtures = HERE.parent / "Fixtures"
    dest = directory / isa
    dest.mkdir()
    shutil.copy(binary, dest / "checker.elf")
    (dest / "LaceProblem.lean").write_text(f"""import Examples.LivenessMC.Trivial
import Lace{isa}
open LaceSpec
namespace Problem
#lace_spec model := Live {{}} {{}}
def decode := decodeCleanCount model
def Goal : Program → Prop := ReturnsLaceResult model {isa} decode
end Problem
""")
    # Assemble the example from the checked fixtures. The checker receives only
    # the resulting source files and the ELF. It never trusts this packaging.
    code = (fixtures / f"Threshold{isa}.lean").read_text()
    code = code.replace("module\n", "import LaceProblem\n", 1)
    code = code.replace("public import ", "import ").replace("@[expose] public section", "")
    code = code.replace("rw [CallSpec,", "erw [CallSpec,")
    model = (fixtures / "Verdict.lean").read_text().removeprefix("import Fixtures.Owner\n")
    model = model.replace("ExampleOwner", "Problem")
    proof = (fixtures / f"Check{isa}.lean").read_text().split("theorem checker_result_correct", 1)[1]
    body = proof.split(":= by", 1)[1].split("#print axioms", 1)[0].rstrip()
    (dest / "Submission.lean").write_text(code + model + f"""
namespace Submission
open Problem

def program : Program := Threshold{isa}.completion 3

theorem correct : Problem.Goal program := by{body}
end Submission
""")
    (dest / "Proof.lean").write_text((HERE / "Proof.lean.in").read_text().replace("@ISA@", isa))


def build(directory):
    directory = directory.resolve()
    directory.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "lace.ld"
        script.write_text(LINKER)
        for arch in CHECKER:
            source = Path(tmp) / f"{arch}.s"
            source.write_text(f""".text
.globl lace, _start
.type lace, %function
lace:
{CHECKER[arch]}.size lace, .-lace
.type _start, %function
_start:
{HARNESS[arch]}.size _start, .-_start
""")
            binary = directory / f"lace-{arch}"
            subprocess.run(["clang", f"--target={arch}-linux-gnu", "-fuse-ld=lld",
                            "-nostdlib", "-static", "-Wl,--build-id=none,-z,max-page-size=4096",
                            "-Wl,-T," + str(script), source, "-o", binary], check=True)
            check_layout(arch, binary)
            smoke(arch, binary)
            example(directory, arch, binary)
            print(f"{binary} passed layout and execution checks ({binary.stat().st_size} bytes)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    build(parser.parse_args().directory)
