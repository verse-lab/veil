# Paxos with the linear-space SCC checker

From the repository root on x86-64 or AArch64 Linux with Clang and the
repository's Lean toolchain, run

```sh
lake build +Veil.Frontend.DSL.Module.Util.ForModelChecker +Lasso.SCC.TarjanSCC
scc=Veil/Core/Tools/LivenessMC/Assembly/SCC
python3 Benchmarks/GenericLasso/Paxos/run.py --samples 7 --cpu 10
```

Choose an available CPU or omit `--cpu`. Use `--skip-lean` for assembly alone.
On x86-64 Linux, adding `--arm-sysroot DIR` cross-compiles a static AArch64
executable with Clang and LLD and runs both properties under `qemu-aarch64`.
The sysroot should contain the target libc and GCC runtime under `DIR/usr`.
Use `--qemu PATH` to select the emulator. Only native timings are reported.

The script prints the location of `results.json` under
`.lake/temporal-asm/sccpaxos/run-*/`. This directory also contains the
native executable, the generated assembly and any cross-compiled executable.
To check the generic engine bytes in an executable against Kraken, set
`run` to that directory and use the applicable command below.

```sh
python3 "$scc/verify_engine.py" --arch x86_64 "$run/X64"
python3 "$scc/verify_engine.py" --arch arm64 "$run/Arm64"
```

The ELF symbol `lasso_scc` covers the generic engine up to the entry point
`lasso_edge`. The C callback, register bridge, allocator, witness recovery and
Paxos model are outside that verification. The benchmark tests these parts.
It does not establish a theorem about the Veil Paxos declaration.

## Product and properties

Both the compiled [Lean Tarjan checker](LeanTarjan.lean) and the assembly
engine call [the same edge provider](Bench.c). It runs
[the existing Paxos actions](../../GenericLace/paxos_model.c) for three acceptors,
three values and one to three ballots. It expands runs of identical actions
according to their multiplicities, preserves repeated votes and adds an
unmarked self-loop at a deadlock. It retains at most one action row, discarding
it when the DFS changes vertices. Returning from a child can therefore
recompute a parent's row. The initial state comes from `paxos_init`.

Each property uses a one-state Büchi monitor with one required mark. The
vertex key is `8 * (state + 1)`. The callback returns zero for end of row and
sets bit 27 on an edge when that edge lacks the mark. No fairness constraints
are imposed.

* **Eventual stability** means every infinite execution eventually has a
  constant state. The monitor marks each state-changing step. An accepting
  loop would permit infinitely many changes. Each changing action in this
  bounded model strictly increases the packed state, so the positive case
  explores the whole reachable graph and all SCCs are singletons.
* **Eventually no more votes** marks every Phase2b action, including a repeated
  vote. An acceptor can vote forever without changing state. This negative
  control exercises an accepting self-loop and witness recovery.

With the default options, [compiled Lean](ValidateStream.lean) checks every
native search result in a separately timed pass. A positive certificate
checks the ranks and missing acceptance marks against the live provider.
A negative certificate checks the stem and cycle edges against that provider.
The [soundness proof](../../../Veil/Core/Tools/LivenessMC/Assembly/SCC/SccVerified.lean) states exactly what is required
of the provider, product and certificate. The measurements trust the C
accessors for immutable tables and the compiled validators.

After timing, the assembly harness also checks the final successful run's root,
parent transitions, reachability counts, closure, SCC ranks and missing marks.
For a failure it replays every packed witness edge, including the reported
closing edge, and checks acceptance. The script checks both verdicts and
compares full-exploration counts with [the existing benchmark](../../Paxos).
The node table has one 64-byte slot per possible packed state plus a sentinel.
Three ballots reserve about 128 MiB. Four ballots require 28 state bits,
exceeding the 24-bit vertex field in this interface.

[Witness recovery](../../../Veil/Core/Tools/LivenessMC/Assembly/SCC/Recover.h) follows parent links for the stem and the live
stack for SCC membership. It searches within the SCC for an edge carrying an
outstanding acceptance mark, then closes the walk at the reported anchor.
With up to four marks, this takes at most five breadth-first passes. Each pass
uses linear space and visits each row in the component at most once. The
witness records the selected packed edge between every pair of vertices,
so parallel edges carrying different marks stay distinguishable.

## Measurements

On a shared x86-64 Linux VM with Lean 4.36.0 and Clang 19.1.7, pinned to
CPU 10, the median **thread CPU times** over seven fresh searches after
one warm-up were as follows. The last column includes the Lean rank check.
AArch64 under QEMU matched both verdicts and the full counts.

| Ballots | States | Actions | Compiled Lean | x86-64 | x86-64 + Lean validation |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 105 | 373 | 0.289 ms | 0.015 ms | 0.032 ms |
| 2 | 6,801 | 30,618 | 15.981 ms | 1.573 ms | 2.556 ms |
| 3 | 362,361 | 1,858,215 | 1,681.921 ms | 379.147 ms | 525.458 ms |

For three ballots the speedups were **4.44×** for search and **3.20×**
including the rank check. Scheduling contention affected the wall times.
The corresponding medians were 5,079 ms, 1,394 ms and 2,079 ms.

The three-ballot negative control returned a 20-vertex witness. This small
search took **29 µs in Lean, 129 µs in x86-64 and 140 µs with the Lean
witness check** in thread CPU time. It finds a cycle after
only 19 discoveries, so allocating a fresh direct-indexed table is expensive
relative to the search.

Timings include on-demand action evaluation, assembly table allocation,
search, and witness construction on failure. Process startup, compilation,
the final C consistency checks and the assembly harness's frees are outside the
timer. The Lean baseline calls Lasso's `tarjanCheck` on the same packed
vertices and uses its hash tables and arrays. These numbers compare two
implementations of SCC search, including data structures and callback costs.
The default `#temporal_check assembly` has different costs. It uses
Veil-generated C, interns the temporal product dynamically and runs without
the independent certificate pass.

## Independent tests of the generic engine

Paxos alone does not exercise multi-vertex SCCs. Run the separate differential
test on native hardware, optionally adding the same `--arm-sysroot DIR` flag.

```sh
python3 "$scc/test_scc.py" --trials 3000
```

The test computes transitive closure independently with Warshall's algorithm.
It checks both verdicts, the set of reachable vertices, ranks and missing marks
for closed components, the live accepting component, and every recovered
witness edge. Cases include zero to four acceptance marks, duplicate actions,
parallel edges with different marks, disconnected and repeated initial
vertices, and dead ends. A separate recovery test checks rejection of malformed
inputs and restoration of the search table.
