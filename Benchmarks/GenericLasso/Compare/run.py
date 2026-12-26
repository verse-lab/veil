"""Compile one native Rotor benchmark and compare it with both checked ELF files."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ASSEMBLY = HERE.parents[2] / "Veil/Core/Tools/Assembly"
sys.path.insert(0, str(ASSEMBLY))
sys.dont_write_bytecode = True
import image
import lace
from library import TEMPORAL, prepare

INTERNED = TEMPORAL / "Interned"
CYCLE = TEMPORAL / "Cycle"
PACKED = CYCLE / "Packed"
ROTOR = CYCLE / "Example/Rotor.lean"

FUNCTIONS = ("lasso_next", "lasso_label", "lasso_dfs", "lasso_mix")
FLAGS = ["-O3", "-DNDEBUG"]


def output(*args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


def proof(work, isa, variant, elf=None):
    """Run the same two public commands used to check a submission."""
    task = work / variant
    interned = variant == "interned"
    command = [sys.executable, "-B", ASSEMBLY / "lace.py" if interned else CYCLE / "cycle.py"]
    options = [ROTOR, "Rotor.temporalAssemblyModel", "--out", task]
    if interned:
        options += ["--temporal", "--interned"]
    if not task.exists():
        output(*command, "init", *options)
        example = INTERNED / "Rotor" if interned else PACKED / "Example"
        shutil.copy(example / "Common.lean", task)
        if interned:
            shutil.copy(example / "Predicates.lean", task)
        for src in (example / isa).iterdir():
            shutil.copy(src, task / isa)
    mode = "elf" if elf else "run"
    log = work / f"{variant}-{mode}.log"
    print("Checking", variant, mode, "with log", log, flush=True)
    arch = "x86_64" if isa == "X64" else "arm64"
    cmd = [*command, "check", *options, "--arch", arch, *(["--elf", elf] if elf else ["--run"])]
    with log.open("w") as stream:
        subprocess.run(cmd, check=True, stdout=stream, stderr=subprocess.STDOUT)
    directory = next(line.removeprefix("Build directory: ") for line in log.read_text().splitlines()
                     if line.startswith("Build directory: "))
    return Path(directory)


def exact_answer(interned, paths):
    env = dict(os.environ, LEAN_PATH=f"{interned}:{paths}")
    cli = output("lean", f"--load-dynlib={interned / 'liblasso.so'}", "--run",
                 INTERNED / "RunInterned.lean", env=env)
    high, ready = map(json.loads, cli.splitlines())
    if high["property"] != "high" or ready["property"] != "readyHigh":
        raise ValueError(f"Unexpected Rotor properties {cli}")
    return [high["explored_states"], [ready["stem"], ready["loop"]]]


def cycle_inputs(work, cycle, paths):
    env = dict(os.environ, LEAN_PATH=f"{cycle}:{paths}")
    data = output("lean", "--run", CYCLE / "Inputs.lean", env=env)
    inputs = dict(map(json.loads, data.splitlines()))
    if list(inputs) != ["high", "readyHigh"] or inputs["high"][0] != inputs["readyHigh"][0] or \
            len(inputs["high"][1]) != len(inputs["readyHigh"][1]):
        raise ValueError(f"Expected the Rotor cycle example, got {inputs}")
    answers = {}
    for prop, (bound, roots) in inputs.items():
        answers[prop] = json.loads(output(cycle / "runner", prop, str(bound), *map(str, roots)))
    high, ready = answers["high"], answers["readyHigh"]
    if high["verdict"] != "holds" or ready["verdict"] != "fails":
        raise ValueError(f"Unexpected Rotor verdicts {answers}")
    decoded = output("lean", "--run", CYCLE / "DecodeWitness.lean", env=env,
                     input=json.dumps([list(inputs).index("readyHigh"), ready["path"]]))
    ready.update(json.loads(decoded))
    bound, roots = inputs["high"]

    # Reference results are read only after the assembly returns to the host.
    def array(xs):
        return "{" + ", ".join(str(int(x)) for x in xs) + "}"

    (work / "Inputs.h").write_text(f"""
enum {{ SLOTS = {bound // 8}, ROOTS = {len(roots)}, EXPLORED = {int(high['explored_keys'])} }};
static const uint64_t high[] = {array(inputs['high'][1])};
static const uint64_t ready_high[] = {array(inputs['readyHigh'][1])};
static const uint64_t path[] = {array(ready['path'])};
""")
    return answers


def runtime(work):
    # These examples use legacy imports. Compile their executable declarations
    # together in module mode to keep elaborator-only plugins out of the binary.
    src = work / "RotorBench.lean"
    target = lace.owner(ROTOR, "Rotor.temporalAssemblyModel", True)
    parts = [TEMPORAL / "LassoBridge.lean", INTERNED / "DfsBridge.lean", ROTOR,
             target, INTERNED / "Rotor/Common.lean", INTERNED / "Rotor/Predicates.lean",
             HERE / "Bench.lean"]
    body = """module
public import Veil
public import Actions
public import Labels
public import FairScan
import all Veil.Core.Tools.LivenessMC.LivenessMC
import all Veil.Core.Tools.LivenessMC.Interface
import all Init.Prelude
import all Init.Data.BitVec.Basic
import all Init.Data.List.Range
meta import Veil.Frontend.DSL.Module.Util.ForModelChecker

run_meta do
  let imports ← Veil.ModelChecker.Compilation.executionImports (← Lean.getEnv)
  IO.FS.writeFile (← IO.getEnv "ROTOR_IMPORTS").get! (Lean.toJson imports).compress
"""
    for part in parts:
        text = part.read_text() if isinstance(part, Path) else part
        text = re.sub(r"^import .*?\n", "", text, flags=re.MULTILINE)
        body += f"\n@[expose] public section\n{text}\nend\n"
    # Both tasks name their model-specific module Common. Include the cycle
    # decoder in the same model context without importing a second Common.
    def excerpt(module, start, end):
        text = (PACKED / module).read_text()
        i = text.index(start)
        return text[i:text.index(end, i)]

    # Use the same definitions as the proven reader. Only view is part
    # of the model plug-in. The remaining functions are checker code.
    body += f"""
public section
open LassoTarget
namespace Submission
abbrev W := BitVec 64
{excerpt("Example/Common.lean", "def view", "def edges")}
{excerpt("Packed.lean", "def current", "def cursor")}
variable {{σ : Type}}
{excerpt("Recover.lean", "def recover", "variable {g")}
abbrev Witness (σ : Type) := Lean.Name → List W → Option (List σ × List σ)
{excerpt("Solution.lean", "def witness", "structure Solution")}
def readResult := witness view
end Submission

def main (args : List String) : IO Unit := benchMain Submission.readResult args
end
"""
    src.write_text(body)
    return src


def compile_c(source, obj):
    subprocess.run(["leanc", *FLAGS, "-DLEAN_EXPORTING", "-c", source, "-o", obj], check=True)
    return obj


def dependencies(work, paths, local, pool):
    """Reuse Lake's native objects, compiling absent or stale ones locally."""
    toolchain = Path(output("lean", "--print-libdir"))
    libs = [Path(p) for p in paths.split(":") if p.endswith("/lib/lean")]
    modules = set(json.loads((work / "imports.json").read_text())) - local

    def build(name):
        rel = name.replace(".", "/")
        lib = next(p for p in libs if (p / f"{rel}.olean").is_file())
        if lib == toolchain:
            return None
        source = lib.parents[1] / "ir" / f"{rel}.c"
        obj = source.with_suffix(".c.o.export")
        if obj.exists() and obj.stat().st_mtime_ns >= source.stat().st_mtime_ns:
            return obj
        return compile_c(source, work / f"{name}.o")

    return list(filter(None, pool.map(build, sorted(modules))))


def compile_bench(work, args, paths):
    env = dict(os.environ, LEAN_PATH=f"{args.interned}:{paths}",
               ROTOR_IMPORTS=str(work / "imports.json"))
    support = ["DfsLoop", "FairBits", "FairScan", "InternedDriver", "Pipeline", "Labels"]
    sources = [runtime(work), TEMPORAL / "Actions.lean",
               *(INTERNED / f"{name}.lean" for name in support)]

    def compile_lean(src):
        c = work / f"{src.stem}.c"
        # RotorBench includes the owner's #temporal_check assembly command.
        # Capture its model without starting a separate search or proof task.
        cmd = ["lean", "-Dweak.veil.assembly.proofOnly=true", "-Dweak.veil.assembly.workspaceDir=",
               "-R", src.parent, "-c", c, src]
        with (work / f"{src.stem}.log").open("w") as log:
            subprocess.run(cmd, check=True, env=env, stdout=log)
        return compile_c(c, c.with_suffix(".o"))

    with ThreadPoolExecutor(args.jobs) as pool:
        objs = list(pool.map(compile_lean, sources))
        objs += dependencies(work, paths, {src.stem for src in sources}, pool)
    objs.append(compile_c(INTERNED / "Bridge.c", work / "Bridge.o"))
    include = Path(output("lean", "--print-prefix")) / "include"
    subprocess.run(["clang", *FLAGS, "-ffunction-sections", "-I", work, "-I", include,
                    "-c", HERE / "Cycle.c", "-o", work / "Cycle.o"], check=True)
    asm = [args.interned / f"{name}.s" for name in FUNCTIONS] + [args.cycle / "lace.s"]
    subprocess.run(["leanc", *FLAGS, work / "Cycle.o", *objs, *asm, "-o", work / "Bench"],
                   check=True)


def check_bytes(exe, args, isa):
    _, machine = image.FIFO["TARGETS"][isa]
    func = image.FIFO["function"]
    lengths = {}
    for symbol in (*FUNCTIONS, "lace"):
        reference = args.cycle / "runner" if symbol == "lace" else args.interned / "liblasso.so"
        code = func(exe, machine, symbol)[2]
        if not code or code != func(reference, machine, symbol)[2]:
            raise ValueError(f"{symbol} differs from {reference}")
        lengths[symbol] = len(code)
    return lengths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--interned", type=Path, help="reuse an interned --run build directory")
    parser.add_argument("--cycle", type=Path, help="reuse a cycle --run build directory")
    parser.add_argument("--rounds", default=15, type=int)
    parser.add_argument("--checks", default=1000, type=int, help="checks in each exact batch")
    parser.add_argument("--cycles", default=250000, type=int, help="checks in each cycle batch")
    parser.add_argument("--jobs", default=3, type=int, help="maximum concurrent compiler jobs")
    parser.add_argument("--cpu", type=int, help="pin the measurement process to this logical CPU")
    args = parser.parse_args()
    if min(args.rounds, args.checks, args.cycles, args.jobs) < 1 or args.cycles >= 2**64:
        parser.error("Use positive counts and fewer than 2^64 cycle checks in a batch")
    isa = {"x86_64": "X64", "aarch64": "Arm64"}[platform.machine()]
    parent = Path(".lake/temporal-asm/comparison").resolve()
    parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
    print("Working directory", work, flush=True)
    with ThreadPoolExecutor(min(args.jobs, 2)) as pool:
        def find(variant):
            return getattr(args, variant) or proof(work, isa, variant)
        args.interned, args.cycle = pool.map(find, ("interned", "cycle"))
    for folder in (args.interned, args.cycle):
        if not (folder / "Check.olean").is_file() or not (folder / "Rotor.olean").is_file():
            parser.error(f"Missing Rotor check in {folder}")
    if not (args.interned / "Complete.olean").is_file():
        parser.error("Expected --interned --run")
    if not (args.cycle / "StatePlugin.olean").is_file():
        parser.error("Expected a packed --run build with the shared witness decoder")
    paths = prepare(isa)
    expected = exact_answer(args.interned, paths)
    answers = cycle_inputs(work, args.cycle, paths)
    if [answers["readyHigh"]["stem"], answers["readyHigh"]["loop"]] != expected[1]:
        raise ValueError("Rotor cycle CLI and interned CLI witnesses differ")
    print("Cycle CLI result", answers, flush=True)
    compile_bench(work, args, paths)
    sizes = check_bytes(work / "Bench", args, isa)
    print("Matching ELF function sizes", sizes, flush=True)
    with ThreadPoolExecutor(min(args.jobs, 2)) as pool:
        list(pool.map(lambda variant: proof(work, isa, variant, work / "Bench"),
                      ("interned", "cycle")))
    info = {"system": platform.platform(), "lean": output("lean", "--version"),
            "flags": FLAGS, "config": vars(args), "matching_bytes": sizes, "cycle": answers}
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    print(info["system"], info["lean"], flush=True)
    raw = output(work / "Bench", str(args.rounds), str(args.checks), str(args.cycles))
    exact, *samples = map(json.loads, raw.splitlines())
    if exact != expected:
        raise ValueError(f"Compiled count or witness differs from the CLI: {exact} != {expected}")
    print("Exact count, stem and loop", exact)
    report = work / "results.json"
    report.write_text(json.dumps(dict(info, exact=exact, samples=samples), default=str, indent=2))
    print(f"Nanoseconds per pair of properties, {args.rounds} rounds")
    for job in ("lean", "hybrid", "cycle"):
        times = [elapsed / n for name, (n, elapsed) in samples if name == job]
        if len(times) != args.rounds:
            raise ValueError(f"Incomplete results for {job}")
        print(f"{job:8} median {median(times):10.1f}   min {min(times):10.1f}   max {max(times):10.1f}")
    print("Raw samples", report)


if __name__ == "__main__":
    main()
