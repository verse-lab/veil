"""Check Pulse's two assembly proofs, the ELF binding and the native callback ABI."""

from pathlib import Path
import json
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ASSEMBLY = HERE.parents[1] / "Assembly"
sys.path.insert(0, str(ASSEMBLY))
from image import FIFO

EXAMPLE = HERE / "Example"
MODEL = "Pulse.temporalAssemblyModel"


def native_call(folder: Path, actions: Path) -> Path:
    """Link the submitted body into a normal host program with a C caller."""
    asm = folder / "next.s"
    asm.write_text(".text\n.balign 4\n.globl lasso_next\n.type lasso_next,%function\n"
                   "lasso_next:\n" + actions.read_text()
                   + '\n.size lasso_next,.-lasso_next\n.section .note.GNU-stack,"",%progbits\n')
    caller = folder / "caller.c"
    caller.write_text("""
#include <stdint.h>
extern uint64_t lasso_next(uint64_t state, uint64_t index);
int main(void) {
    for (uint64_t state = 2; state <= 3; ++state) {
        if (lasso_next(state, 0) != (state ^ 1)) return 1;
        if (lasso_next(state, 1) != state + 2) return 2;
        if (lasso_next(state, 2) != 0) return 3;
        if (lasso_next(state, UINT64_MAX) != 0) return 4;
    }
    return 0;
}
""")
    exe = folder / "caller"
    subprocess.run(["clang", "-fuse-ld=lld", "-O2", caller, asm, "-o", exe], check=True)
    return exe


def test(folder: Path) -> None:
    source = EXAMPLE / "Pulse.lean"
    task = folder / "temporal task"

    def run(command, *args, failure=None, owner=source, model=MODEL, out=task):
        cmd = [sys.executable, ASSEMBLY / "lace.py", command, owner, model,
               "--temporal", "--out", out, *args]
        print(command, model, *args, flush=True)
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if failure is not None:
            if p.returncode == 0 or failure not in p.stdout:
                raise RuntimeError(f"expected rejection containing '{failure}'\n{p.stdout}")
        elif p.returncode:
            raise RuntimeError(p.stdout)
        return p.stdout

    run("init")
    run("init", failure="exists")
    assert MODEL in (task / "LassoTarget.lean").read_text()
    assert "--temporal" in (task / "AGENT.md").read_text()
    common = task / "Common.lean"
    shutil.copyfile(EXAMPLE / "Common.lean", common)
    for arch, isa in [("x86_64", "X64"), ("arm64", "Arm64")]:
        for name in ("Actions.s", "Proof.lean"):
            shutil.copyfile(EXAMPLE / isa / name, task / isa / name)
        args = ["--arch", arch]
        host = platform.machine() == FIFO["TARGETS"][isa][0]
        if host:
            run("check", *args, "--until", "image", "--run", failure="requires a full")
            result = run("check", *args, "--run")
            records = [json.loads(line) for line in result.splitlines() if line.startswith("{")]
            assert records == [
                {"property": "eventuallyFair", "verdict": "holds", "explored_states": 2},
                {"property": "eventuallyBit", "verdict": "fails",
                 "stem": [{"bit": False}], "loop": [{"bit": False}, {"bit": False}]}]
        else:
            run("check", *args, "--run", failure="host architecture")
            result = run("check", *args)
        assert f"Checked linked_correct for {MODEL} on {isa}" in result
        assert "linked_correct uses #[" in result
        elf = Path(next(line[5:] for line in result.splitlines() if line.startswith("ELF: ")))
        assert (elf.parent / "LassoImage.lean").is_file()
        machine = FIFO["TARGETS"][isa][1]
        offset, _, code = FIFO["function"](elf, machine, "lasso_next")
        assert code

        # Reuse the exact same submission for a new owner with two initial
        # states and a different property, linked into an ordinary application.
        if host:
            exe = native_call(folder, task / isa / "Actions.s")
            other = folder / "second task"
            target = dict(owner=EXAMPLE / "TwoRoots.lean", model="TwoRoots.both", out=other)
            run("init", **target)
            for name in ("Common.lean", f"{isa}/Proof.lean", f"{isa}/Actions.s"):
                shutil.copyfile(task / name, other / name)
            proof = run("check", *args, "--elf", exe, **target)
            assert f"Checked linked_correct for TwoRoots.both on {isa}" in proof
            subprocess.run([exe], check=True, timeout=10)
        else:
            run("check", *args, "--until", "image", "--elf", elf)

        # Corrupt the actual function while preserving the ELF headers and symbol.
        altered = folder / f"{isa}-altered"
        data = bytearray(elf.read_bytes())
        data[offset] ^= 1
        altered.write_bytes(data)
        run("check", *args, "--until", "image", "--elf", altered, failure="does not match")

    # Keep every target state unchanged, but give each step the other action's label.
    original = common.read_text()
    swapped = original.replace("then .toggle else .idle", "then .idle else .toggle")
    assert swapped != original
    common.write_text(swapped)
    run("check", "--arch", "x86_64", "--until", "common", failure="Common.lean:")
    common.write_text(original)

    (task / "X64/Check.lean").write_text("theorem linked_correct : True := trivial\n")
    run("check", "--arch", "x86_64", failure="differs from the generated target")
    print("Both linked temporal proofs and all rejection checks passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="veil-lasso-") as tmp:
        test(Path(tmp))
