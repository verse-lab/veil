#!/usr/bin/env python3
"""Compare visited maps in compiled Lace searches. Run with Python 3 from the Veil checkout."""

import argparse
import json
from pathlib import Path
import platform
import re
import runpy
import shutil
from statistics import median
import subprocess
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
bench = SimpleNamespace(**runpy.run_path(str(ROOT / "scripts/bench-model-check.py")))
CASES = {
    "EWD840": "{ n := 6 } {}",
    "TwoPhaseCommit": "{ RM := Fin 7 } {}",
}
MAPS = {
    "tree": "TreeMapShard",
    "hamt": "HAMTMapShard",
    "hash": "HashMapShard",
    "cached": "CachedMapShard",
}
WORKERS = 4
ARGV = bench.thread_argv(WORKERS, 20, 1)


def source_for(model, variants):
    """Keep the original actions, field representations, checks and extraction."""
    spec = ROOT / "Examples/TLA" / f"{model}.lean"
    before, _, after = spec.read_text().split("-- TEST ONLY")
    imports = "public import Veil\n"
    if "cached" in variants or "hash" in variants:
        imports += "public import Veil.Util.CachedMapShard\n"
        imports += "public meta import Veil.Util.CachedMapShard\n"
    checks = [
        f"#model_check compiled {CASES[model]} (seenSet := {MAPS[v]}) "
        f"(parallelCfg := some {{ numSubTasks := {WORKERS} }})"
        for v in variants
    ]
    return before.replace("public import Veil\n", imports, 1) + "\n".join(checks) + after


def counters(out, run):
    """Include the full label, with its parameters, in each action comparison."""
    if not run["success"] or run["termination"] != "explored_all_reachable_states":
        raise RuntimeError(f"Incomplete search: {run}")
    progress = json.loads(bench.tail_text(out / run["stderr"]).splitlines()[-1])
    metrics = progress["details"]["modelCheck"]["metrics"]
    if metrics["queue"] or metrics["distinctStates"] != run["explored_states"]:
        raise RuntimeError(f"Inconsistent final progress: {run}")
    return {
        "result": run["result"],
        "distinct": metrics["distinctStates"],
        "generated": metrics["statesFound"],
        "diameter": metrics["diameter"],
        "actions": [{"label": a["label"], "generated": a["statesGenerated"]}
                    for a in metrics["actionStats"]],
    }


def check_native(out, model, folder, expected):
    """Cross-check both slot computations in a copy of the emitted Lean 4.36 C."""
    arch = {"x86_64": "X64", "aarch64": "Arm64"}.get(platform.machine())
    if not arch or platform.system() != "Linux":
        raise RuntimeError("--check-native requires Linux x86-64 or AArch64")
    here = Path(__file__).parent
    asm = (here / f"{arch}.lean").read_text().split("⸨prog|", 1)[1].split("⸩", 1)[0]
    header = (here / "slot.c").read_text()
    header += '__asm__(' + json.dumps(".text\n" + asm + "\n") + ');\n'
    if arch == "Arm64":
        header += "extern unsigned long long cache_slot_asm(unsigned long long, unsigned long long);\n"
        invoke = "cache_slot_asm(h, 0x9e3779b97f4a7c15ULL)"
    else:
        header += "extern unsigned long long cache_slot_asm(unsigned long long);\n"
        invoke = "cache_slot_asm(h)"
    header += f"""
static unsigned long long checked_slot(unsigned long long h, unsigned long long lean_slot) {{
    unsigned long long native = {invoke};
    if (native != lean_slot || native != cache_slot(h)) __builtin_trap();
    return native;
}}
"""
    # Match the entire computation, including the use of each intermediate.
    pattern = (r"^(\w+) = 11400714819323198485ULL;\n"
               r"(\w+) = lean_uint64_mul\((\w+), \1\);\n"
               r"(\w+) = 48ULL;\n"
               r"(\w+) = lean_uint64_shift_right\(\2, \4\);$")
    code = (folder / "ModelCheckerMain.c").read_text()
    code, count = re.subn(pattern, r"\g<0>\n\5 = checked_slot(\3, \5);", code, flags=re.MULTILINE)
    if count != 2:
        raise RuntimeError(f"Expected insert and lookup in the generated C, found {count} sites")
    with tempfile.TemporaryDirectory() as tmp:
        build = Path(tmp)
        shutil.copyfile(folder / "imports.json", build / "imports.json")
        (build / "ModelCheckerMain.c").write_text(header + code)
        subprocess.run(["lake", "script", "run", "veilModelCheckBuild", "Native.lean", build],
                       cwd=ROOT, check=True)
        logs = out / "runs" / f"{model}-native"
        logs.mkdir(parents=True, exist_ok=True)
        run = bench.run_binary(build / "ModelCheckerMain", ARGV, logs, WORKERS, 0, timeout=180)
        if counters(out, run) != expected:
            raise RuntimeError(f"{model}: native search differs from baseline")
    print(f"{model}: Lean, C and {arch} slots matched throughout search", flush=True)


def benchmark(out, model, variants, rounds, native):
    with tempfile.TemporaryDirectory(dir=ROOT, prefix="ShardBench") as tmp:
        # A unique stem confines build cleanup to this invocation.
        source = Path(tmp) / f"{Path(tmp).name}_{model}.lean"
        source.write_text(source_for(model, variants))
        try:
            print(f"Building {model} {CASES[model]} ...", flush=True)
            entries = bench.build_spec(ROOT, out, model, source.relative_to(ROOT), timeout=600)
            for entry in entries:
                if entry["status"] != "ok":
                    raise RuntimeError(entry["error_message"])
            binaries = [Path(e["build"]["built_binary"]) for e in entries]
            if len(entries) != len(variants) or len(set(binaries)) != len(variants):
                raise RuntimeError(f"Expected a different compiled checker for each map: {binaries}")
            commands = list(zip(variants, binaries))
            samples = {v: [] for v in variants}
            expected = None
            for rep in range(rounds + 1):
                start = rep % len(commands)
                for variant, binary in commands[start:] + commands[:start]:
                    logs = out / "runs" / f"{model}-{variant}"
                    logs.mkdir(parents=True, exist_ok=True)
                    run = bench.run_binary(binary, ARGV, logs, WORKERS, rep, timeout=180)
                    actual = counters(out, run)
                    if expected is None:
                        expected = actual
                        print(f"{model}: {actual['distinct']} distinct, {actual['generated']} generated, "
                              f"diameter {actual['diameter']}, {len(actual['actions'])} action labels", flush=True)
                    if actual != expected:
                        raise RuntimeError(f"{model} {variant} round {rep}: {actual} differs from {expected}")
                    if rep:  # round zero warms up every binary and checks its answers
                        samples[variant].append(run)
                    print(f"{rep:2} {variant:8} {run['checker_elapsed_ms']:6} ms checker "
                          f"{1000 * run['wall_seconds']:6.0f} ms wall", flush=True)
            if native:
                cached = entries[variants.index("cached")]["build"]
                check_native(out, model, Path(cached["build_folder"]), expected)
        finally:
            bench.drop_builds(ROOT, source)

    medians = {}
    print(f"{model} medians ({rounds} rounds after warm-up)")
    for variant, runs in samples.items():
        internal = median(r["checker_elapsed_ms"] for r in runs)
        wall = median(round(1000 * r["wall_seconds"]) for r in runs)
        rss = median(r["max_rss_mb"] for r in runs)
        medians[variant] = {"checker_ms": internal, "wall_ms": wall, "rss_mib": rss}
        print(f"{variant:8} {internal:7.1f} ms checker {wall:7.1f} ms wall {rss:6.1f} MiB peak RSS")
    return {"instance": CASES[model], "counts": expected, "medians": medians, "runs": samples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=7, help="timed rounds after one warm-up")
    parser.add_argument("--only", choices=CASES, help="run just this model")
    parser.add_argument("--variants", nargs="+", choices=MAPS, default=list(MAPS))
    parser.add_argument("--check-native", action="store_true",
                        help="also check C and assembly on every cached search lookup and insertion")
    args = parser.parse_args()
    if args.rounds < 1 or len(args.variants) != len(set(args.variants)):
        parser.error("Use a positive round count and distinct variants")
    if args.check_native and "cached" not in args.variants:
        parser.error("--check-native requires the cached variant")
    bench.check_root(ROOT)
    (ROOT / ".lake").mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(dir=ROOT / ".lake", prefix="shard-bench-"))
    print(f"Logs and results in {out}", flush=True)
    (out / "build").mkdir()
    results = {"checkout": bench.checkout_info(ROOT), "host": bench.host_info(), "models": {}}
    for model in [args.only] if args.only else CASES:
        results["models"][model] = benchmark(out, model, args.variants, args.rounds, args.check_native)
        bench.save_json(out / "results.json", results)


if __name__ == "__main__":
    main()
