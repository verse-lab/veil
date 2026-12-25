"""Generate and compare Veil actions. All build output lives outside the source tree."""
import argparse
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

from binary import check_binary, linked_bytes, test_mutation
from certificate import certificate
from cases import CASES
from emit import emit
from reference import reference

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOST = platform.machine()
START = {"x86_64": "call main; mov %eax, %edi; mov $60, %eax; syscall",
         "aarch64": "bl main; mov x8, #93; svc #0"}


def lower(cases, out):
    """Feed closed instances to Lean. Only the Lean extractor knows the actions."""
    modules = sorted({m for m, _, _ in cases.values()})
    subprocess.run(["lake", "build", *modules], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-R", HERE, "-o", out / "Compiler.olean",
                    HERE / "Compiler.lean"], cwd=ROOT, check=True)
    commands = ["import Compiler", *(f"import {m}" for m in modules),
                "set_option maxHeartbeats 10000000", "open Veil",
                "local instance : LogSwitch := ⟨false⟩"]
    for tag, (_, ns, system) in cases.items():
        commands += [f"open {ns} in", f'#emit_actions "{tag}" ({system})']
    source = out / "Batch.lean"
    source.write_text("\n".join(commands) + "\n")
    env = dict(os.environ, LEAN_PATH=str(out), VEIL_ACTION_DIR=str(out))
    subprocess.run(["lake", "env", "lean", source], cwd=ROOT, env=env, check=True)


def validate(model, directory, arch, variant=None):
    """Compare native leaves, inlined expansion, and C to every ordered Veil edge."""
    variant = variant or arch
    def clang(*args):
        subprocess.run(["clang", f"--target={arch}-linux-gnu", "-O3", "-ffreestanding",
                        *args], cwd=directory, check=True)

    (directory / "start.s").write_text(f"""
.text
.globl _start
_start: {START[arch]}
.section .rodata
.balign 8
.globl graph, graph_end
graph:
.incbin "graph.bin"
graph_end:
""")
    clang("-Dexpand=expand_c", "-c", "actions.c", "-o", "actions.o")
    exe = directory / f"validate-{variant}"
    clang("-DVALIDATE", "-I.", "-static", "-nostdlib", "-fuse-ld=lld",
          "start.s", f"{variant}.s", HERE / "driver.c", "actions.o", "-o", exe)
    n = check_binary(model, variant, exe)
    test_mutation(model, variant, exe)
    subprocess.run([*([f"qemu-{arch}"] if arch != HOST else []), exe], check=True)
    print(f"{variant} matched all records and {n} ELF leaf bodies, rejected bit flip", flush=True)
    return linked_bytes(model, variant, exe)


def bench(model, directory, rounds):
    total = math.prod(c["size"] for c in model["cells"])
    edges = (directory / "graph.bin").stat().st_size // 16 - total
    if not edges:
        raise ValueError("No edges to time")
    commands = {"Veil": [directory / "ModelCheckerMain", "--bench"]}
    variants = [("C", "actions.c"), (HOST, f"{HOST}.s")]
    if HOST == "x86_64" and model["width"] <= 31:
        variants.append(("short_x86_64", "short_x86_64.s"))
    for variant, source in variants:
        exe = directory / f"bench-{variant}"
        subprocess.run(["clang", "-O3", "-march=native", "-I.", HERE / "driver.c",
                        source, "-o", exe], cwd=directory, check=True)
        commands[variant] = [exe]
    samples = {k: [] for k in commands}
    order = list(commands)
    for i in range(rounds + 1):
        for name in order:
            # Give the short native loops enough work for stable clock measurements.
            reps = max(1, (100_000 if name == "Veil" else 4_000_000) // total)
            output = subprocess.check_output([*commands[name], str(reps)], text=True)
            ns, count = map(int, output.split())
            if count != reps * edges:
                raise RuntimeError(f"{name} returned {count} edges, expected {reps * edges}")
            if i:
                samples[name].append(ns / (reps * total))
        order = order[1:] + order[:1]
    result = {k: round(statistics.median(v), 2) for k, v in samples.items()}
    (directory / "timings.json").write_text(json.dumps(samples, indent=2))
    print(f"{directory.name} median ns per input {result}", flush=True)


def obligations(model, case, directory, bodies):
    # Emit the goals even when the automatic proof would be too expensive.
    prove = all(c["index"] is None and c["ctors"] for c in model["cells"]) and model["width"] <= 9
    for target, arch in [("x86_64", "X64"), ("aarch64", "Arm64")]:
        proof = certificate(model, case, arch, prove=prove, bodies=bodies.get(target),
                            short_bodies=bodies.get("short_x86_64"))
        (directory / f"Check{arch}.lean").write_text(proof)
    print(f"{directory.name} generated goals" + (" and model proofs" if prove else ""), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="new directory for generated files")
    parser.add_argument("--only", choices=CASES)
    parser.add_argument("--instance", nargs=3, metavar=("MODULE", "NAMESPACE", "SYSTEM"),
                        help="compile another Veil instance with the same compiler")
    parser.add_argument("--generate-only", action="store_true", help="skip exhaustive tests and timing")
    parser.add_argument("--native-only", action="store_true", help="run only the host ISA")
    parser.add_argument("--rounds", type=int, default=5, help="timed sweeps after warm-up, zero skips")
    args = parser.parse_args()
    if args.rounds < 0 or (args.only and args.instance):
        parser.error("Use nonnegative rounds and a single model selection")
    cases = {"custom": args.instance} if args.instance else ({args.only: CASES[args.only]} if args.only else CASES)
    if args.out:
        out = args.out.resolve()
        out.mkdir(parents=True)
    else:
        out = Path(tempfile.mkdtemp(prefix="actions-", dir=ROOT / ".lake"))
    print(f"Generated files in {out}", flush=True)
    lower(cases, out)
    for name, (module, namespace, system) in cases.items():
        model = json.loads((out / f"{name}.json").read_text())
        directory = out / name
        emit(model, directory)
        if args.generate_only:
            obligations(model, cases[name], directory, {})
            continue
        count = math.prod(c["size"] for c in model["cells"])
        if count > 1_048_576:
            raise ValueError("Too many inputs for exhaustive validation. Use --generate-only.")
        imports = f"import {module}\nopen {namespace}"
        exe = reference(model, imports, system, directory)
        graph = directory / "graph.bin"
        subprocess.run([exe, graph], check=True)
        print(f"{name} {count} states, {graph.stat().st_size // 16 - count} ordered edges", flush=True)
        bodies = {}
        for arch in ([HOST] if args.native_only else START):
            bodies[arch] = validate(model, directory, arch)
            if arch == "x86_64" and model["width"] <= 31:
                bodies["short_x86_64"] = validate(model, directory, arch, "short_x86_64")
        obligations(model, cases[name], directory, bodies)
        if args.rounds:
            bench(model, directory, args.rounds)


if __name__ == "__main__":
    main()
