# Paxos model execution with Lace and Lasso

The benchmark uses [the original protocol](../../../../Examples/TLA/Paxos.lean)
with three acceptors, three values unless indicated, minimal majority quorums,
`maxBallot := 2` and `OrdList` sets. The three-value runs reached **362,361 distinct states** and
reported no violation. Enumeration yielded **1,858,215 transitions** before
deadlock stuttering, counting duplicates. The packed snapshot arena used
264,198,048 bytes. Each search starts from its initial state and generates
successors on demand.

Lace checks both **Consistency** and **TypeOK**. The temporal benchmark
checks **□ TypeOK**. Speedups compare implementations of the same checker
and property. No comparison between the two properties is intended.

## Compiled Lean and linked assembly after both changes

The compiled safety check now uses [a single scan](../../../../Veil/Util/DecidableQuantifiers.lean)
for `∀ a b : Fin n, P a ∧ P b → a = b`. In Paxos this evaluates `Chosen`
at most once per value and stops at the second witness. The protocol is
unchanged. In three single-core x86-64 trials per variant, the median
for three values fell from 13.53 s to 8.13 s with Lean search and from
14.35 s to 8.47 s with the assembly FIFO calling compiled Lean.
The temporal property does not use this invariant.

The following separate run compared the updated checkers directly.
Each of three blocks ran the variants in shuffled order on one logical
CPU of the same Linux x86-64 VM. Example builds ran concurrently. Times
are process medians, with compilation and proof checking excluded.

| Values | Search and model | Wall (s) | CPU (s) | Peak MiB |
| ---: | --- | ---: | ---: | ---: |
| 3 | Compiled Lean | 9.77 | 9.74 | 134 |
| 3 | Assembly FIFO with compiled Lean | 10.31 | 10.20 | 136 |
| 3 | Linked assembly | 2.36 | 2.36 | 267 |
| 5 | Compiled Lean | 34.01 | 33.35 | 268 |
| 5 | Linked assembly | 6.03 | 5.97 | 719 |

Linked assembly was 4.14× and 5.64× faster in these runs, with higher
peak memory for full snapshots. All runs agreed on the verdict and the
distinct state count. The compiled and linked checkers share the safety
properties. The default `#model_check assembly` command uses the middle
configuration with compiled model execution.

## Checking Phase 2a once per ballot

The [assembly filter](README.md#parameters-and-optional-filtering) skips
impossible proposal ballots before the nested choice loops. The table
compares the default native executables at `9e1a091c` with the filter
in place. Both sides use assembly model execution without the optional C
filter. Lace uses the linked safety checker. Standalone Lasso still uses
the [C caller](README.md#lasso-with-paxos-assembly-actions).

| Checker | Values | States | Before (s) | After (s) | Speedup | Peak MiB before → after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Lace | 3 | 362,361 | 8.00 | 2.13 | 3.75× | 267 → 267 |
| Lace | 5 | 947,129 | 32.53 | 6.54 | 4.97× | 719 → 720 |
| Lasso | 3 | 362,361 | 6.90 | 2.44 | 2.83× | 278 → 278 |

These are median process wall times on Linux x86-64 in a VM. Each
configuration ran pinned to a single logical CPU with a fresh process
per trial. Each block shuffled the order of the variants. There were
five blocks for three values and three blocks for five values. Other
cores ran builds and other benchmarks. Times include allocation, search
and reporting. Peak RSS comes from `wait4`. For five values use
`3 5 2 2100000 2048` with the same executable. All runs reported no
violation. No native ARM64 timing was available.

The Lasso blocks also included the optional C filter. With that filter
enabled, the median went from 2.11 s to 2.28 s. The two filters perform
overlapping work. The speedup above compares the default builds.

## Earlier baseline on native x86-64

The following two tables predate the assembly filter. They show the
separate effects of changing the search, the model and the host in an
earlier run. Compare timings within each experiment.

Linux on a QEMU virtual CPU, pinned to logical CPU 12 with
`LEAN_NUM_THREADS=1`. Each cell lists three separate process wall times
in seconds, including startup, allocation, search and reporting. Compilation
and proof checking are excluded. Peak RSS is the median of the process
high-water marks from `wait4`. Other cores were available to proof builds.

| Checker | Search | Model execution | Trials (s) | Median (s) | Speedup | Peak MiB |
| --- | --- | --- | --- | ---: | ---: | ---: |
| Lace | Lean | compiled Lean | 14.56, 13.70, 13.54 | 13.70 | 1.00× | 131.9 |
| Lace | assembly | compiled Lean | 14.97, 13.89, 13.97 | 13.97 | 0.98× | 133.1 |
| Lace | assembly | assembly | 6.56, 6.50, 6.29 | 6.50 | 2.11× | 266.5 |
| Lasso | Lean | compiled Lean | 18.74, 17.59, 18.53 | 18.53 | 1.00× | 322.3 |
| Lasso | assembly | compiled Lean | 18.04, 17.42, 18.60 | 18.04 | 1.03× | 317.1 |
| Lasso | Lean | assembly, Lean host | 8.50, 8.30, 8.11 | 8.30 | 2.23× | 384.4 |
| Lasso | assembly | assembly, Lean host | 8.05, 7.62, 7.41 | 7.62 | 2.43× | 375.4 |
| Lasso | assembly | assembly, standalone | 7.30, 7.28, 7.00 | 7.28 | 2.55× | 278.2 |
| Lasso | assembly | assembly, Lean host, C filter | 3.19, 3.05, 3.09 | 3.09 | 5.99× | 377.3 |
| Lasso | assembly | assembly, standalone, C filter | 1.97, 1.93, 1.81 | 1.93 | 9.61× | 278.2 |

Changing the search alone left compiled Paxos within about 3% of the
compiled baseline. Replacing model execution reduced the elapsed time by
more than half for both checkers. Lace paid for the speedup with about
twice the peak memory. Its interner stores complete packed states.

The earlier assembly model considered every action label. The optional
`--filtered` Lasso build computed reply masks in C. That reduced the
number of Phase 2a combinations checked by the assembly. At these parameter
sizes, each skipped proposal ballot avoids 3 values × 3 quorums × 8
selection masks. The [filter proof](RuntimeFilter.lean) establishes
equality of the entire ordered change list. The C implementation of the
filter and the [Lasso caller](README.md#lasso-with-paxos-assembly-actions)
are outside the machine proof.

## Earlier baseline on ARM64 under QEMU user emulation

One wall-time sample per configuration on the same host. These validate
execution under emulation and give no native ARM64 speedup estimate.

| Checker | Model execution | Wall time (s) | Peak MiB |
| --- | --- | ---: | ---: |
| Lace | assembly | 21.10 | 275.9 |
| Lasso | assembly, standalone | 23.07 | 287.3 |
| Lasso | assembly, standalone, C filter | 6.60 | 287.0 |

## Reproduce

Use the [build instructions](README.md#running-the-checks) and
[compare the linked functions](README.md#build-and-compare-binaries).
The five-argument executables take `3 3 2 400000 400`. The two last
arguments reserve key capacity and arena MiB. `LassoMain` takes `3 3 2`,
optionally preceded by `--lean-search`. Build the optional C filter with
`--filtered` on either Lasso build command. The resulting executable is
under the corresponding `filtered/` subdirectory.

For the compiled controls, make temporary copies of the Paxos example.
Keep the declarations through `#gen_executable` and replace the example
commands before `end Paxos`. Use the following in the safety copy.

```lean
#model_check compiled { value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
  maxBallot := 2, MsgSet := OrdList _, AcceptorSet := OrdList _ } {} (sequential := true)
#model_check assembly { value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
  maxBallot := 2, MsgSet := OrdList _, AcceptorSet := OrdList _ }
```

In the temporal copy add this declaration just before `#gen_spec`.

```lean
temporal (only := check) [alwaysTypeOK] □ ⌜∀ a, maxVBal a ≤ maxBal a⌝
```

Use these commands after `#gen_executable`.

```lean
#temporal_check compiled { value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
  maxBallot := 2, MsgSet := OrdList _, AcceptorSet := OrdList _ } {}
#temporal_check assembly { value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
  maxBallot := 2, MsgSet := OrdList _, AcceptorSet := OrdList _ } {}
```

Elaborate with `lake env lean -Dveil.modelChecker.buildOnly=true FILE.lean`.
Run the printed binaries directly, pinning every executable to one CPU
with `taskset -c 12 env LEAN_NUM_THREADS=1` or another available CPU.
The ordinary assembly commands above still use compiled model execution.
