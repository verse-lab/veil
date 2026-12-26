"""Compare the sequential compiled command and the x86-64 FIFO on 100M states."""

import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import time

HERE = Path(__file__).resolve().parent
GENERIC = HERE.parent
ROOT = GENERIC.parents[1]
OUT = ROOT / ".lake/generic-lace/scale"
FIFO = runpy.run_path(str(GENERIC / "fifo-build.py"))


def support():
    # The experimental modules are outside Lake. As for the Paxos oracle,
    # compile the sources of the decoder and its dependencies in one unit.
    actions = GENERIC.parent / "ActionCodegen"
    files = [actions / f"{m}.lean" for m in ("Search", "Result", "LaceSpec")]
    files += [GENERIC / f"{m}.lean" for m in ("Engine", "Fifo", "History", "Recovery", "Specification")]
    for path in files:
        text = path.read_text()
        body = text[text.index("@[expose] public section"):]
        # Veil's trace syntax reserves this identifier in the combined module.
        if path.stem == "LaceSpec":
            body = re.sub(r"\bactions\b", "«actions»", body)
        yield body + "\nend\n"


def native(model):
    body = model[model.index("set_option"):model.index("#model_check")]
    body += "#gen_executable\nend ToggleRotate100\n"
    driver = (HERE / "Main.lean.in").read_text()
    source = OUT / "Scale.lean"
    source.write_text(driver.replace("-- INSERT DECODER", "\n".join(support()))
                      .replace("-- INSERT MODEL", body))
    main = OUT / "ModelCheckerMain.c"
    subprocess.run(["lake", "env", "lean", "-R", OUT, "-c", main, source],
                   env={**os.environ, "SCALE_IMPORTS": str(OUT / "imports.json")}, check=True)
    fixed = FIFO["quotation"](GENERIC / "CodeX64.lean", "fixed")
    code = fixed + (HERE / "actions.s").read_text()
    asm = ".text\n.balign 4\n.globl lace\n.hidden lace\n.type lace,%function\n" + code + ".size lace,.-lace\n"
    with main.open("a") as out:
        out.write((HERE / "bridge.c").read_text())
        out.write("__asm__(" + json.dumps(asm) + ");\n")
    subprocess.run(["lake", "script", "run", "veilModelCheckBuild", source, OUT], check=True)
    exe = OUT / "ModelCheckerMain"
    _, address, linked = FIFO["function"](exe, 62, "lace")
    if address % 4 or linked != FIFO["assemble"](code, "x86_64-linux-gnu"):
        raise ValueError("linked x86-64 function differs from assembled loop and actions")
    return exe


def check_actions(exe):
    # Return each row entry directly to the C test. Preserve jump distances
    # to lace_accept and check that all action bytes match the timed binary.
    symbols = subprocess.check_output(["nm", exe], text=True)
    offsets = {m[2]: int(m[1], 16) for m in re.finditer(
        r"^([0-9a-f]+) [tT] (lace_accept|lace_next)$", symbols, re.MULTILINE)}
    distance = offsets["lace_next"] - offsets["lace_accept"]
    stub = OUT / "probe.s"
    stub.write_text(f"""
.text
.globl probe
probe:
  movq %rdi, %r9
  movq %rsi, %r10
  jmp lace_next
lace_accept:
  ret
  .org lace_accept + {distance}
.type lace_next,%function
lace_next:
{(HERE / "actions.s").read_text()}
.size lace_next,.-lace_next
.section .note.GNU-stack,"",%progbits
""")
    test = OUT / "probe"
    subprocess.run(["clang", "-O3", HERE / "check.c", stub, "-o", test], check=True)
    _, start, linked = FIFO["function"](exe, 62, "lace")
    _, _, rows = FIFO["function"](test, 62, "lace_next")
    if linked[offsets["lace_next"] - start:] != rows:
        raise ValueError("action test and benchmark bytes differ")
    subprocess.run([test], check=True)


def stock(model):
    source = OUT / "AsmLaceCmd100.lean"
    source.write_text(model)
    log = subprocess.check_output(["lake", "env", "lean", "-R", OUT,
        "-Dveil.modelChecker.buildOnly=true", "-Dveil.modelChecker.maxStoredBuilds=0",
        "-Dveil.modelChecker.maxStoredCheckers=0", source], text=True)
    info = next(line for line in log.splitlines() if line.startswith("VEIL_BUILD_ONLY "))
    return Path(json.loads(info.removeprefix("VEIL_BUILD_ONLY "))["binary"])


def measure(name, exe):
    # Keep stdin open, as the compiled checker accepts cancellation on it.
    stdout, stderr = OUT / f"{name}.json", OUT / f"{name}.log"
    with stdout.open("wb") as out, stderr.open("wb") as err:
        start = time.perf_counter()
        with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=out, stderr=err) as child:
            _, status, usage = os.wait4(child.pid, 0)
            elapsed = time.perf_counter() - start
            child.returncode = os.waitstatus_to_exitcode(status)
            if child.returncode:
                raise RuntimeError(f"{name} exited with {child.returncode}, see {stderr}")
    result = json.loads(stdout.read_text())
    if result != {"termination_reason": {"kind": "explored_all_reachable_states"},
                  "result": "no_violation_found", "explored_states": 100000000}:
        raise ValueError(f"{name} returned {result}")
    print(f"{name}  {elapsed:.3f} s  {usage.ru_maxrss / 2**20:.3f} GiB peak RSS", flush=True)
    return elapsed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-only", action="store_true", help="skip the larger Lean baseline")
    parser.add_argument("--build-only", action="store_true")
    args = parser.parse_args()
    os.chdir(ROOT)
    OUT.mkdir(exist_ok=True, parents=True)
    model = (HERE / "ToggleRotate100.lean.in").read_text()
    asm = native(model)
    if not args.native_only:
        lean = stock(model)
    if not args.build_only:
        check_actions(asm)
        elapsed = measure("assembly", asm)
        if not args.native_only:
            print(f"{measure('compiled', lean) / elapsed:.2f}x speedup")
