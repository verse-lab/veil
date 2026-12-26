# Comparing three Rotor checks

From the repository root on Linux, use the same Lean, Clang, LLD and Kraken setup
as [the assembly checker](../../../Veil/Core/Tools/LivenessMC/Assembly/README.md). Run

```sh
python3 Benchmarks/GenericLasso/Compare/run.py
```

This creates fresh tasks from the checked-in [Rotor model](../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Example/Rotor.lean)
and the [interned](../../../Veil/Core/Tools/LivenessMC/Assembly/Interned/Rotor) and [packed](../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/Example)
plug-ins. It runs both checkers with `--run`, compiles
a native benchmark, compares all five assembly functions byte for byte with
the CLI artifacts and reruns both proof checks with `--elf` on that benchmark.
The latter checks use the functions' actual addresses in the new executable.
The C harness, compiler, host ABI and external DFS handler bridge remain outside
the assembly proofs.

Use `--cpu N` to pin the measurement process to an available logical CPU.
To reuse existing **Rotor** builds, pass `--interned DIR --cycle DIR` with
the two “Build directory” paths printed by successful `--run` checks from
this checkout. Use the default packed interface for the second build.
The first directory contains `liblasso.so` and the second contains
`runner`. The benchmark still checks its own ELF.

The script prints a work directory under `.lake/temporal-asm/comparison/`.
It contains the proof logs, generated sources, executable and `results.json`.
Each raw sample is `[variant, [pairs, elapsed_nanoseconds]]`.

## Measurement

One iteration checks **both** `high` and `readyHigh` on the same four-state model.

* **lean** runs the original `model.check` with compiled Lean actions and
  the interned Lasso algorithm.
* **hybrid** runs the interned algorithm with assembly successors, predicates,
  DFS request dispatch and a packed Streett scan operation. Lean still handles
  the intern table, search frames, fairness data and witnesses. Both exact
  variants read the model through an IO reference on each iteration, call
  a non-inlined wrapper and compare the count and ordered stem and loop with
  a reference result. The driver also checks that result against the CLI.
* **cycle** uses the [shared packed checker](../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/README.md).
  The Rotor plug-in implements one product edge. The assembly FIFO and
  monitor are identical to the ones used by [Branch](../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/Branch).
  For each property the host supplies the original ordered roots, runs
  the search, checks its result and resets every used queue slot and
  marker. It checks the count for `high` and reads the predecessor path
  for `readyHigh`. The timer includes building a fresh Lean list from that
  path, [decoding the witness](../../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/Recover.lean) and comparing
  both the stem and the loop with the original Lean result.

The cycle contract allows any valid counterexample. Rotor happens to produce
the same state lists in all three versions. The cycle search explores a
different graph and counts packed keys. Its timing cannot isolate the effect
of replacing Lean instructions with assembly.

All three run inside one compiled process. The script combines the executable
declarations of the model, shared decoder, FFI bindings and harness into
one Lean module so elaboration-only plug-ins can be left out of the executable. It uses
`lean -c`, `leanc -O3 -DNDEBUG`, Lake runtime objects and Clang at `-O3` for
the C cycle host. It checks the full example proofs separately.

These are **warm** measurements. Each implementation first performs a quarter
batch untimed. The starting implementation rotates every round. The default
15 rounds each contain 1,000 pairs for each exact variant and 250,000 pairs
for the cycle variant. Use `--rounds`, `--checks` and `--cycles` to change those
sizes. Each sample divides elapsed monotonic wall time by the number of pairs.
The report gives the median and range of those batch averages.

Every search starts afresh. Model loading, CLI input preparation, compilation,
proof checking, process startup, initial workspace allocation, JSON output and warmup
are outside the timers. This benchmark does not measure cold command latency.

## Rotor results with the shared checker

These measurements used Lean 4.36.0 on a Linux x86-64 VM with `--cpu 10`.
The repeat ran `taskset -c 10 ./Bench 15 1000 250000` on the same verified
benchmark ELF. Times are medians in microseconds per **pair** of properties,
with ranges in parentheses.

| Implementation | First run (µs) | Repeat (µs) |
| --- | ---: | ---: |
| Compiled Lean | 150.570 (109.939–292.276) | 157.615 (107.752–288.195) |
| Exact interned hybrid | 185.247 (132.425–295.903) | 179.296 (125.762–332.263) |
| Generic packed assembly | 3.888 (2.616–8.359) | 3.580 (2.857–4.324) |

All three reported that `high` holds and `readyHigh` fails. The exact
checks counted four states for `high`. The packed checker counted six keys.
It returned `[32, 131112, 131104]` for the failure. The decoded stem and
loop matched the exact checks in every iteration.

The 319-byte `lace` function comprises 289 bytes of shared checker code
and 30 bytes of Rotor edge code. The comparison uses the generic monitor
and decoder throughout. The older Rotor-specific monitor is available
only by opting into `--custom-monitor`.

The hybrid was slower than compiled Lean in both runs. The packed checker
was about 39× and 44× faster on this four-state example. VM scheduling
caused substantial variation, and the packed algorithm may do much more
work on larger models. See the [scaling test](../Packed/README.md).
