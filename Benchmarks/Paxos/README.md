# A specialized native Lace search for Paxos

[The checker](paxos.c) runs a breadth-first search of
[Veil's Paxos model](../../Examples/TLA/Paxos.lean). The default is the
[repository benchmark](../TLA/Paxos/Paxos.cfg) with three acceptors, three
values, all three size-two quorums and four ballots. It checks quorum
intersection, `Consistency` and `TypeOK`. The model disables deadlock checking.

**Verification scope.** With [`--kraken`](#what-kraken-proves), every FIFO
expansion calls an assembly function proved equivalent to Veil's
`Paxos.Consistency` for the supplied votes. The proof covers the complete
function on both architectures. The surrounding search still has open
proof obligations. Every search starts from the initial state at runtime.
The executable contains no stored exploration graph, completion threshold
or expected verdict.

## Run it

From the repository root on Linux with Clang and LLD installed, run

```sh
p=Benchmarks/Paxos
d=.lake/paxos
"$p/build.sh" "$d/paxos" -march=native
"$d/paxos"
"$d/paxos" --workers 8
"$p/build.sh" "$d/paxos-votes" --kraken -march=native
"$d/paxos-votes" --workers 1
"$d/paxos" --max-ballot 1 --fuel 6801
"$d/paxos" --max-ballot 1 --fuel 6802
```

[build.sh](build.sh) compiles the C source to assembly, leaves the assembly
next to the binary as `paxos.s`, and links that file. On an ARM64 Linux host
use the same commands. For cross-execution with a Linux AArch64 GCC sysroot,
the matching cross libraries and QEMU user mode, use

```sh
"$p/build.sh" "$d/paxos-arm64" --target=aarch64-linux-gnu \
  --sysroot="$SYSROOT" --gcc-toolchain="$SYSROOT/usr" -static
qemu-aarch64 "$d/paxos-arm64" --workers 4
```

`--max-ballot` is the inclusive upper bound from the benchmark, between
0 and 3. Veil reserves ballot zero for the absence of a vote, so the four
actual ballots in its state are numbered 1 through 4.

`--workers` defaults to 1. Use 2 through 255 for parallel BFS. The calling
thread is one of the workers. Choose a count that fits your CPU allocation.
The default mode is `--mode fifo`. A separate [grouped search](#grouped-search)
is available with `--mode summary` on one worker.

The JSON output uses [Lace verdict codes](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Result.lean).
A `verdict` of 0 means unfinished, 1 means complete and safe, and 4 means
a safety violation. A violation includes packed `states`, `labels` and
`failed` (bit 0 for Consistency and bit 1 for TypeOK). `visited` counts
distinct discoveries. `edges` includes duplicate choices and self-loops.
`steps` counts dequeues, including the final check of the empty queue.
For example, the two-ballot search is still unfinished at fuel 6,801 and
completes at 6,802. The default budget is the maximum unsigned 64-bit value.

## Results

| MaxBallot | Ballots | States | Ordered transitions | Steps to completion |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 105 | 373 | 106 |
| 1 | 2 | 6,801 | 30,618 | 6,802 |
| 2 | 3 | 362,361 | 1,858,215 | 362,362 |
| 3 | 4 | 17,436,705 | 99,029,628 | 17,436,706 |

All four searches completed safely. On the full benchmark, x86-64 and ARM64
under QEMU produced byte-identical logs. An independent FIFO replay and
compiled Veil evaluation of all 17,436,705 source states matched every
ordered edge, label, multiplicity and invariant result.

## Multicore comparison

Elapsed process time on the four-ballot model, in milliseconds. Each cell
includes startup, initialization, search, cleanup and shutdown. None
includes compilation or log export. Both current builds use the new FIFO
algorithm and visit all 17,436,705 states. The assembly build additionally
packs the votes and calls `paxos_consistency` at each state.

| Workers | Previous native | Current native | Speedup over previous | With Kraken-checked consistency |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1,879 | 408 | 4.60× | 598 |
| 2 | 1,689 | 220 | 7.69× | 326 |
| 4 | 1,168 | 125 | 9.38× | 171 |
| 8 | 796 | 90.8 | 8.77× | 109 |
| 16 | 568 | 70.9 | 8.01× | 83.0 |

The paired columns are medians of five fresh processes per build and
worker count. The previous binary used a bitmap for serial search and
a shared owner table for parallel search. The order alternated between
builds and worker counts. The assembly column comes from a separate
seven-round run. The current native checker scaled by 5.76× from one to
16 workers. The assembly build scaled by 7.20×. The 16-worker native
times ranged from 66 to 80 ms. A previous sample of the older checker
measured 485 ms, illustrating the variation across sessions.

These measurements used Veil 5d18271a, Lean 4.36.0, Clang 19.1.7 with
`-O3 -march=native` and the first available CPUs on a 16-vCPU x86-64
Linux VM. ARM64 under QEMU is a correctness test only.

For comparison, a previous run of the stock compiled parallel Lace driver
with progress reporting took **274.06 s** with 16 workers, averaging
12.1 CPUs. It reported the same verdict and 17,436,705 states. It counts
the initial state as generated, giving 99,029,629 generated states. A
sequential Lace run took 1,057.22 s. Both stock measurements are single
runs, with overlapping work, so use the paired native columns for the
optimization comparison.

On the smaller three-ballot problem the new native process times were
11.6, 10.9, 9.6, 8.8 and 12.4 ms with 1, 2, 4, 8 and 16 workers (nine
rounds). Earlier three-round compiled Lace medians were 13.29, 9.72,
5.76, 4.16 and 4.50 s. Worker startup is significant on small searches.

Use [scale.py](scale.py) to pin each pair of runs to the same set of logical
CPUs. At one worker it runs sequential Lace. At larger counts it uses Lace's
production MapReduce search, `HAMTMapShard`, threshold 20 and one substep.
The requested worker count controls both Lean's thread pool and the number
of subtasks. Each run must match the expected verdict, discoveries and edge
count. The script reverses the order of worker counts on alternate rounds
and prints medians to stderr and individual JSON records to stdout.

```sh
"$p/build-oracle.sh" 2 "$d/oracle-2"
python3 "$p/scale.py" "$d/paxos" --max-ballot 2 \
  --oracle "$d/oracle-2/ModelCheckerMain" > "$d/three-paired.jsonl"
python3 "$p/scale.py" "$d/paxos" --max-ballot 2 --rounds 9 > "$d/three.jsonl"
python3 "$p/scale.py" "$d/paxos" --max-ballot 3 --rounds 5 > "$d/four.jsonl"
python3 "$p/scale.py" "$d/paxos-votes" --rounds 7 > "$d/assembly.jsonl"
```

With a saved native binary, pass `--baseline path/to/binary` to interleave
the two executables. On smaller hosts pass `--workers 1 2 4`. For the stock 16-worker
run, use the repository benchmark driver on a fresh output directory.

```sh
run=$(mktemp -d .lake/paxos-stock.XXXXXXXX)
python3 scripts/bench-model-check-prepare.py "$run/src" StockPaxos=Examples/TLA/Paxos.lean
LEAN_NUM_THREADS=16 python3 scripts/bench-model-check.py "$run/src/StockPaxos.lean" \
  --threads 16 --threshold 20 --sub-steps 1 --out "$run/results" --repeat 1
```

## Why this representation works

* A prepare can be absent, or present with any of eight sets of replies.
  After a proposal there are four possible reply sets covering a quorum,
  three possible values and eight sets of voters. This gives
  `1 + 8 + 4 × 3 × 8 = 105` possible encodings per ballot. Each fits in
  seven bits. A 64-bit frontier entry contains a 28-bit state key and
  36 bits describing which events could discover a new state.
* Each acceptor's highest promise or vote determines its current ballot.
  After promising ballot `b`, it cannot vote below `b`. Thus the most recent
  vote below `b` in the final history is precisely the one it reported in
  that promise. All vote values come from the corresponding proposals.
* Phase 2a normally enumerates a value, a quorum and a subset of acceptors.
  A selected set covering a given pair must be the pair or all three.
  The checker tests both choices using the highest prior vote of the selected
  responders. [discovery.h](discovery.h) tracks the latest vote value
  for each pair and for all three responders in four two-bit fields.
  The event mask preserves the order of distinct outcomes. Extra copies
  and self-loops still count towards the transition total.
* Every vote also counts as participation. This makes `maxVBal ≤ maxBal`
  hold by construction. The Veil comparison independently checks the three
  mutable maps and every omitted message payload. A value is chosen when a
  ballot has at least two voters. Two distinct chosen values fail Consistency.
* A normal search retains two BFS layers. If an invariant fails, the
  checker replays the search with a discovery log, checks that the
  failure and counters match, and reconstructs the first path.
  An explicit `--states` or `--rows` request keeps the log from the start.

This specialization assumes the exact actions and invariants of the linked
Veil file. It supports smaller ballot bounds with the same acceptors, values
and quorums. It has no symmetry reduction and uses exact state keys. Stock
Lace uses 63-bit fingerprints. The checker has no pick log, interactive
progress, cancellation or arbitrary Veil frontend.

## How FIFO search preserves order

Every nontrivial transition adds exactly one message. All shortest paths
to a state have the same length, and FIFO takes the lexicographically
first path in action order. [FirstDiscovery.md](FirstDiscovery.md)
derives a local test for extending such a path. This is the key step that
removes the shared visited table. An entry records which actions would
have occurred earlier if the child had already been the target.

The implementation evaluates 40 event positions per state, filters out
self-loops and later paths, and builds only first discoveries. Workers
take contiguous ranges of a layer using an atomic range counter. They
write privately and commit in range order. Two barriers separate layers.
A partial fuel budget splits just the prefix to be expanded. On failure,
later ranges are discarded. The `--rows` option re-expands the discovery
log using the independent scalar implementation to serialize every
labelled transition and duplicate.

The old FIFO, the new serial and 16-worker FIFO and both assembly builds
on x86-64 and emulated ARM64 produced byte-identical full discovery logs.
The [audit build](audit.h) checks each discovery against an independent
bitmap FIFO, counts every row's transitions and checks invariant flags.

## Grouped search

```sh
"$d/paxos" --mode summary
```

[summary.h](summary.h) is an alternative runtime safety algorithm.
It constructs histories one ballot at a time in ascending order. Any
reachable final set of messages can be sent in this order. Earlier
votes by a responder precede its promise, and extra replies preserve the
original proposal witness. For each prefix, the latest vote value among
each of the four responder sets and the already chosen value determine
every legal extension and whether a conflicting decision appears.

The algorithm sums multiplicities for equal summaries. A later promise
or vote blocks earlier Phase 1b and 2b choices by that acceptor. Phase 1a
and 2a counts persist. After four ballots just 34 groups represent the
17,436,705 reachable states. The independent audit matched every group's
state count and all four edge counters. The median time was 5.44 ms for
a fresh process or 50 μs per search over repeated batches of 1,000
(11 batches on one CPU). These figures measure grouped counting. The
multicore table measures the explicit FIFO.

Summary mode supports one worker and no row or state export. If fuel is
insufficient or a conflict is detected, it runs FIFO to recover the exact
prefix or first counterexample. An output of `"groups":0` indicates that
fallback. The Kraken consistency function runs only in FIFO expansion.

## What Kraken proves

Use the host build above, or supply cross-toolchain flags after `--kraken`.

```sh
"$p/build.sh" "$d/paxos-votes-arm64" --kraken --target=aarch64-linux-gnu \
  --sysroot="$SYSROOT" --gcc-toolchain="$SYSROOT/usr" -static
qemu-aarch64 "$d/paxos-votes-arm64"
Benchmarks/verify-native.sh Paxos "$d/paxos-votes" "$d/paxos-votes-arm64"
```

One executable alone also suffices. The last command builds the pinned
Kraken dependency. It [extracts](worker_elf.py) the complete
`paxos_consistency` symbol in a unique executable load segment, embeds its
bytes in [the theorem](Linked.lean.in), and checks both the decoded
instructions and the Kraken call proof. It rejects unexpected axioms.

```lean
theorem linked_consistency (s : S) (x : Word) (h : Represents x s) :
    returns LaceSpec.X64 decode linkedBytes x 0 ↔ consistent s
```

The ARM64 theorem uses `LaceSpec.Arm64`. [VoteSpec.lean](VoteSpec.lean)
defines `consistent` using the original `Paxos.Consistency` on the
four-ballot Veil state. `Represents` says exactly which Phase 2b messages
are encoded in the argument and excludes votes at the zero sentinel.
Bits `16*a + 4*(b-1) + v` represent acceptor `a` voting at Veil ballot
`b` for value `v`. The routine finds quorums by taking a bitwise majority,
unions the values chosen across ballots, then clears one chosen bit.
A nonzero remainder means a conflict.

The stronger [return equation](CheckedVotes.lean) covers every 64-bit
input and output. [x86-64](ConsistencyX64.lean) and
[ARM64](ConsistencyArm64.lean) preserve their ABIs, including the caller's
memory. The two linked proofs use only standard Lean axioms. Changing one
shift in either executable made the proof fail. The trust boundary includes
Python's ELF extraction, the [x86-64](DecodeConsistencyX64.lean) and
[ARM64](DecodeConsistencyArm64.lean) opcode rules, and Kraken's semantics.

Separately, [KernelX64.lean](KernelX64.lean) and
[KernelArm64.lean](KernelArm64.lean) prove register updates in the
default compiler-generated worker. Match them to a particular build with

```sh
python3 "$p/check-block-x64.py" "$d/paxos"
python3 "$p/check-block-arm64.py" "$d/paxos-arm64"
```

These checks depend on the compiler version, target and instruction
selection. They cover six x86-64 and nine ARM64 instructions between
loads and stores. The entry register values are hypotheses. The proofs
leave the C packing code, table construction, discovery algorithm, memory
operations, control flow, and scheduling open. **There is no end-to-end
Kraken proof of the sequential or parallel search.**

## Compare against Veil

[Oracle.lean](Oracle.lean) obtains the system and properties via the same
elaborator as `#model_check`. In sequential mode it calls Lace's
[`bfsStep`](../../Veil/Core/Tools/ModelChecker/Concrete/Sequential.lean).
The small regression compares complete rows and boundary budgets, detects
damaged logs, and checks that deliberately ignoring prior votes yields a
12-step counterexample with two different decisions.

```sh
python3 Benchmarks/Paxos/test.py
python3 Benchmarks/Paxos/test.py --full  # also compare all discoveries with 1 and 16 workers
```

For the full instance, each row log takes about 2 GB. The parallel audit
temporarily uses another copy. Use a smaller job count on a smaller machine.

```sh
"$p/build-oracle.sh" 3 "$d/oracle-3"
"$d/paxos" --rows "$d/full-3.rows"
python3 "$p/validate.py" "$d/oracle-3/ModelCheckerMain" "$d/full-3.rows" -j 12
qemu-aarch64 "$d/paxos-arm64" --rows "$d/full-3.arm64.rows"
cmp "$d/full-3.rows" "$d/full-3.arm64.rows"
```

[validate.py](validate.py) starts at the empty initial history, reconstructs the
FIFO using full wire keys, and rejects missing, reordered, unsafe or extra rows.
The compiled oracle decodes each row, computes the original Veil transitions
and invariants, validates the redundant fields and re-encodes the expected
row. The audit covers completed safe searches. A direct comparison with the
ordinary sequential search is also possible, independently of the replay.

```sh
taskset -c 4 "$d/oracle-3/ModelCheckerMain" --fuel 20000000
for i in 1 2 3 4 5; do taskset -c 4 "$d/paxos" --fuel 20000000; done
```

## What Lean proves

[History.lean](History.lean) proves recovery of each acceptor's promise
payloads, votes and current fields under the local Paxos guards. It also
proves the highest-prior-vote calculation. [Packing.lean](Packing.lean)
proves that valid four-ballot snapshots have injective FIFO keys below 2²⁸
and that the earlier ownership scheme has injective indices below 105⁴.
Its hypotheses include the local histories, a shared proposal table,
a quorum before a proposal and a proposal before any vote.

The native executable can export its discovered states as a certificate.
For a small example, run

```sh
"$d/paxos" --max-ballot 1 --states "$d/states-1"
"$p/certify.sh" 1 "$d/states-1"
```

[Closure.lean](Closure.lean) proves that a set containing the initial states,
closed under all Veil actions and free of violations, rules out a Lace
counterexample at every fuel value. [Replay.lean](Replay.lean) checks that
condition. Separately, [OnePass.lean](OnePass.lean) checks both sides of
the reported completion boundary in a single sequential Lace search.
Stability of finished results then gives

```lean
theorem paxos_result (fuel : Nat) :
    (model bound).check fuel = if words.length < fuel then
      some (.noViolationFound words.length .exploredAllReachableStates) else none
```

The general lemmas use only standard Lean axioms. The concrete one- and
two-ballot replays use `native_decide`, trusting Lean's evaluator. Use the
parallel row audit for the full benchmark. The current proofs cover the
mathematical encoding, safety certificate and reference result. Proving
that the linked BFS code satisfies [the Kraken binary
equivalence](../ActionCodegen/Binary/Equality.lean) remains open.

## File format

Each file contains little-endian 64-bit words. A state has one 15-bit lane
per ballot, earliest ballot first. Bit 0 records a prepare. Bits 1–9 contain
one three-bit promise payload per acceptor (0 absent, otherwise 1 plus the
prior vote's Veil ballot). Bits 10–11 hold the proposal (0 absent, otherwise
1 plus the value). Bits 12–14 identify voters. See [Decode.lean](Decode.lean).

`--states` writes one word per state in discovery order after clean completion.
`--rows` writes the state, failed-invariant mask and number of successful
edges, followed by a label and target for every edge. The label codes are
`b`, `10 + a`, `20 + b`, `30 + a` for Phase 1a, 1b, 2a and 2b respectively,
using the positive Veil ballot and zero-based acceptor.
