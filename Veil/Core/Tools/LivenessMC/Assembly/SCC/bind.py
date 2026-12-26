"""Produce an SCC engine, a Kraken quotation, and matching proofs for a linked ELF."""

from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "Assembly"))
import image


def generate(isa, out):
    out.mkdir(exist_ok=True, parents=True)
    subprocess.run([sys.executable, HERE / "program.py", out], check=True)
    subprocess.run([sys.executable, HERE / isa / "emit.py", out], check=True)
    engine = HERE / isa / "Engine.s"
    if engine.read_bytes() != (out / "Engine.s").read_bytes():
        raise ValueError(f"{engine} differs from the generated program. Regenerate with {isa}/emit.py")
    return image._actions(engine, isa)


def link(isa, actions, out, elf, run):
    name = "lasso_scc"
    engine = generate(isa, out)
    model = image._actions(actions, isa)
    body = engine + model
    asm = out / f"{name}.s"
    asm.write_text(f".text\n.balign 4\n.globl {name}\n.hidden {name}\n.type {name},%function\n"
                   + body + f'.size {name},.-{name}\n.section .note.GNU-stack,"",%progbits\n')
    if run:
        # A separate, untrusted copy of the edge procedure is used only to
        # propose a walk. Lean checks the walk against the model afterwards.
        probe = out / "probe.s"
        if isa == "X64":
            prologue, epilogue = "  movq %rdi, %rax\n  movq %rsi, %r11\n", "  ret\n"
        else:
            prologue, epilogue = "  mov x7, x0\n  mov x8, x1\n", "  mov x0, x7\n  ret\n"
        probe.write_text(".text\n.globl lasso_probe\nlasso_probe:\n" + prologue
                         + "lasso_edge:\n" + model + "lasso_resume:\n" + epilogue
                         + '.section .note.GNU-stack,"",%progbits\n')
        elf = out / "runner"
        subprocess.run(["clang", "-fuse-ld=lld", "-no-pie", "-std=c11", "-O3",
                        "-Wall", "-Wextra", "-Werror", HERE / "Runner.c", asm,
                        probe, "-o", elf], check=True)
    elif elf is None:
        elf = out / name
        target = image.FIFO["TARGETS"][isa][0] + "-linux-gnu"
        subprocess.run(["clang", f"--target={target}", "-fuse-ld=lld", "-nostdlib",
                        "-static", f"-Wl,-e,{name}", asm, "-o", elf], check=True)
    image.bind(isa, elf, out, name, "LaceImage", body, body, actions, True)
    return elf


def bind_engine(isa, out, elf):
    """For a foreign provider, bind just the generic prefix of its executable."""
    engine = generate(isa, out)
    image.bind(isa, elf, out, "lasso_scc", "LaceImage", engine, engine,
               out / "Engine.s", True)
