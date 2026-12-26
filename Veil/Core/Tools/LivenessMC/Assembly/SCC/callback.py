"""Link the SCC engine to an external C edge stream for tests and benchmarks."""

from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
FLAGS = ["-O3", "-Wall", "-Wextra", "-Werror"]


def run_recovery_test(work):
    test = work / "TestRecover"
    subprocess.run(["clang", *FLAGS, HERE / "TestRecover.c", "-o", test], check=True)
    subprocess.run([test], check=True)


def build_engine(work, arch, sources, callback, cross=None):
    asm = work / f"{arch}.s"
    stub = (HERE / arch / "Callback.s").read_text().replace("CALLBACK", callback)
    # Scope the function symbol to the generic code verified by verify_engine.py.
    asm.write_text(".text\n.globl lasso_scc\n.type lasso_scc, %function\n"
                   + (HERE / arch / "Engine.s").read_text()
                   + "\n.size lasso_scc, lasso_edge - lasso_scc\n" + stub)
    exe = work / arch
    opts = []
    if cross:
        opts = ["--target=aarch64-linux-gnu", f"--sysroot={cross}",
                f"--gcc-toolchain={cross / 'usr'}", "-static", "-fuse-ld=lld"]
    subprocess.run(["clang", *opts, *FLAGS, asm, *sources, "-o", exe], check=True)
    return exe
