"""Linked assembly components of the exact Lasso interned algorithm."""

from pathlib import Path
import subprocess

import image

HERE = Path(__file__).resolve().parent / "Temporal" / "Interned"
TEMPLATES = HERE / "templates"
SHARED = ("DfsLoop", "FairBits", "Kernel", "Execution", "Pipeline", "InternedDriver",
          "FairScan", "Labels", "EndToEnd")
IMAGES = ("LassoImage", "LabelImage", "DfsImage", "FairImage")


def theorem(model: str, isa: str) -> str:
    return ((TEMPLATES / "Complete.lean.in").read_text()
            .replace("@ISA@", isa).replace("@MODEL@", model))


def init(task: Path, model: str, isa: str) -> None:
    sub = task / isa
    (sub / "Complete.lean").write_text(theorem(model, isa))
    (sub / "LabelProof.lean").write_text(
        (TEMPLATES / "LabelProof.lean.in").read_text().replace("@ISA@", isa))
    (sub / "Labels.s").write_text(("#" if isa == "X64" else "//")
                                  + " Supply the body of lasso_label including ret. See AGENT.md.\n")


def link(isa: str, task: Path, out: Path, elf: Path | None, run: bool) -> Path:
    arch, _ = image.FIFO["TARGETS"][isa]
    parts = (("lasso_next", task / isa / "Actions.s"),
             ("lasso_label", task / isa / "Labels.s"),
             ("lasso_dfs", HERE / isa / "Loop.s"),
             ("lasso_mix", HERE / isa / "Mix.s"))
    bodies = {}
    files = []
    for name, source in parts:
        body = f"{name}:\n" + image._actions(source, isa)
        bodies[name] = body
        asm = out / (name + ".s")
        # The unverified bridge starts at the end of the DFS symbol.
        extra = (HERE / isa / "Bridge.s").read_text() if name == "lasso_dfs" else ""
        asm.write_text(f".text\n.balign 4\n.globl {name}\n.hidden {name}\n.type {name},%function\n"
                       + body + f".size {name},.-{name}\n" + extra
                       + '\n.section .note.GNU-stack,"",%progbits\n')
        files.append(asm)
    if elf is None:
        elf = out / "liblasso.so"
        opts = ["clang", "-fuse-ld=lld", "-fPIC", "-shared", "-O2"]
        if run:
            prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
            opts += ["-I", str(prefix / "include"), "-Wl,-z,now"]
            for bridge in (HERE.parent / "LassoBridge.lean", HERE / "DfsBridge.lean"):
                c = out / (bridge.stem + ".c")
                subprocess.run(["lean", "-R", bridge.parent, "-o", out / (bridge.stem + ".olean"),
                                "-c", c, bridge], check=True)
                files.append(c)
            files.append(HERE / "Bridge.c")
        else:
            # The cross-ISA library expects the host to provide veil_lasso_handler.
            opts += [f"--target={arch}-linux-gnu", "-nostdlib"]
        subprocess.run([*opts, *files, "-o", elf], check=True)
    for (name, source), module in zip(parts, IMAGES, strict=True):
        image.bind(isa, elf, out, name, module, bodies[name], bodies[name], source, True)
    return elf
