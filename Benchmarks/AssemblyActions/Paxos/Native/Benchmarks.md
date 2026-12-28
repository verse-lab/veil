# Paxos model execution with Lace and Lasso

The benchmark uses [the original protocol](../../../../Examples/TLA/Paxos.lean)
with three acceptors, three values, minimal majority quorums, `maxBallot := 2`
and `OrdList` sets. Every run reached **362,361 distinct states** and
reported no violation. Enumeration yielded **1,858,215 transitions** before
deadlock stuttering, counting duplicates. The packed snapshot arena used
264,198,048 bytes. Each search starts from its initial state and generates
successors on demand.

Lace checks both **Consistency** and **TypeOK**. The temporal benchmark
checks **□ TypeOK**. Speedups compare implementations of the same checker
and property. No comparison between the two properties is intended.

## Native x86-64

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

The default assembly model considers every action label. The optional
`--filtered` Lasso build also computes reply masks in C. That reduces the
number of Phase 2a combinations checked by the assembly. At these parameter
sizes, each skipped proposal ballot avoids 3 values × 3 quorums × 8
selection masks. The [filter proof](RuntimeFilter.lean) establishes
equality of the entire ordered change list. The C implementation of the
filter and the [Lasso caller](README.md#lasso-with-paxos-assembly-actions)
are outside the machine proof.

## ARM64 under QEMU user emulation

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
