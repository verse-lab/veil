# Generic visited maps for Lace

**Try `HashMapShard` first when memory permits.** It was the fastest of four
maps on two complete parallel searches. The measured wall-time speedups over
the default tree were 1.19× and 1.17×. These results leave the 100× goal open.

The [action generation experiment](../ActionCodegen/README.md) measures
specialized transition code separately and checks its effect on sequential Lace.

The [implementation](../../Veil/Util/CachedMapShard.lean) works at Lace's
existing [`MapShard` interface](../../Veil/Util/ShardedMapUInt.lean).
The models below are benchmark inputs. The checker uses Veil's own initial
states, transitions, constraints, invariants, deadlock checks, action counters
and trace recovery. Neither map inspects any model field, label or action.
Lasso and default checker settings are unchanged.

## Usage

In a Veil `module` file, import the optional module for compilation and
interpretation.

```lean
public import Veil
public import Veil.Util.CachedMapShard
public meta import Veil.Util.CachedMapShard
```

Append `(seenSet := HashMapShard)` or `(seenSet := CachedMapShard)` after the
theory argument of a parallel `#model_check`. The sequential checker has its
own log. No native libraries or proof dependencies are needed for either option.

* `HashMapShard` exposes the existing verified `Std.HashMap` instance with the
  argument order expected by `seenSet`. A shared map may copy its bucket array
  on the first write in each layer. Very deep searches with narrow frontiers
  are worth testing separately.
* `CachedMapShard` adds a direct-mapped cache for positive lookups to
  `HAMTMapShard`. Once a shard has 1,024 entries, the next insertion allocates
  65,536 slots, initially filled with the just-inserted key. Subsequent
  insertions replace one slot. Each cache costs about 512 KiB of pointers
  or immediate values on a 64-bit target, plus transient copies. The threshold
  and size are experimental. A hit requires equality of the whole fingerprint.
  On any miss, the HAMT answers. The HAMT holds every predecessor entry.

These maps preserve Lace's existing fingerprint semantics. A cache collision
is harmless. Two model states with the same fingerprint still share an entry.
The [completeness argument](../../Veil/Core/Tools/ModelChecker/Concrete/MapReduceLemmas.lean)
requires injectivity on reachable states for the chosen state view.

## Complete searches

Veil `5d18271a` with these changes, Lean 4.36.0, Linux x86-64 KVM guest.
Four workers, threshold 20, one substep. Each cell gives median **process
wall time in ms** and peak RSS in MiB across five rotating rounds after one
warm-up. Each run starts a new compiled checker and includes progress and
result reporting. Compilation and native validation runs are excluded.

| Visited map | [EWD840](../../Examples/TLA/EWD840.lean) with seven nodes | [TwoPhaseCommit](../../Examples/TLA/TwoPhaseCommit.lean) with seven resource managers |
| --- | ---: | ---: |
| `TreeMapShard` | 1,212 / 127.9 | 1,334 / 133.9 |
| `HAMTMapShard` | 1,141 / 129.8 | 1,210 / 133.8 |
| `HashMapShard` | **1,022** / 136.4 | **1,140** / 155.1 |
| `CachedMapShard` | 1,071 / 138.3 | 1,216 / 152.9 |

The table used a local abbreviation for `Std.HashMap` identical to the
exported `HashMapShard`. The cache improved on the tree in both runs and
was close to the ordinary HAMT on TwoPhaseCommit. Variation between runs
exceeded some of the differences. Both alternatives cost memory on these
models. This small sample gives no reason to switch the default.

All four completed without a violation. The harness compared the result,
number of distinct states, generated total including initial states, diameter,
empty final queue and generated count for every parameterized action label
on every run. When several actions reach the same new state, worker order can
affect which action first discovers it.

| Input | Distinct | Generated | Diameter | Labels |
| --- | ---: | ---: | ---: | ---: |
| EWD840 | 172,286 | 4,494,725 | 20 | 16 |
| TwoPhaseCommit | 296,448 | 2,744,706 | 22 | 37 |

The [regression](../../VeilTest/Regression/CachedMapShard.lean) exercises
overlapping worker results, a failing invariant with two specific picks in
the recovered trace, both standard fingerprint types and three keys with
one cache slot. It also checks lookup after replacement and update, including
an earlier version of the log.

## Proof boundaries

1. Lean checks the cache invariant and every `MapShard` law. All cached
   keys already belong to the log. This proof works for arbitrary key and
   value types with the required instances, independently of slot quality.
2. [Lace.lean](Lace.lean) proves that the Lean index equals the
   [64-bit specification](Spec.lean) and fits in 16 bits. Multiplication
   wraps before the logical right shift.
3. [X64.lean](X64.lean) and [Arm64.lean](Arm64.lean) prove the return
   value, calling convention and memory frame of the slot operation using
   Kraken under the stated layout and entry conditions. The SysV function
   loads its multiplier. The AAPCS64 function takes that constant in `x1`.
   [Clight.lean](Clight.lean) exhibits a terminating, event-free execution
   of a hand-transcribed CompCert4Lean Clight function with unchanged memory.
4. Production Lace runs Lean code. The optional native check instruments
   a temporary copy of the emitted C at both slot computations. It compares
   the Lean result with [slot.c](slot.c) and the assembly extracted from
   the proof, traps on disagreement and uses the assembly result. This passed
   for both full searches on x86-64. The standalone tests passed on native
   x86-64 and emulated ARM64. There are no ARM64 timings.

The native proofs cover the slot operation. Parsing C, Lean and C compilation,
assembly, linking, memory access in the running checker and the instrumentation
remain outside that result. The ordinary shard needs no foreign calls.
The earlier [research notes on Morrison and Breitner](../KeptMarks/README.md#lessons-from-other-verified-programs)
cover possible ways to extend the proof through the compiler and object file.

## Reproduce

From the repository root with the usual Veil dependencies, run the pieces
independently.

```sh
lake build Veil VeilTest
python3 Benchmarks/CachedMapShard/run.py --rounds 5
Benchmarks/CachedMapShard/verify.sh
Benchmarks/CachedMapShard/smoke.sh
python3 Benchmarks/CachedMapShard/run.py --variants cached --rounds 1 --check-native
```

[run.py](run.py) uses the repository's [benchmark runner](../../scripts/bench-model-check.py).
It creates temporary copies of the input modules and changes their imports
and test commands. Logs and JSON results go to a fresh `.lake/shard-bench-*`
directory. The optional native check expects Linux and the Lean 4.36 emitted
C pattern. The freestanding smoke test needs Clang, LLD and QEMU user mode for
the other target. It compares C with assembly on edge cases and one million
pseudorandom inputs per ISA.

[verify.sh](verify.sh) uses the [same pinned checkouts](../KeptMarks/README.md#reproduce)
and the [shared driver](../verify-native.sh). The eight audited declarations
use only `propext`, `Classical.choice` and `Quot.sound`. The calling-convention
proofs adapt Kraken examples under [its MIT license](../KeptMarks/LICENSE.kraken).

## Where a larger speedup might come from

Changing the visited map leaves successor construction, hashing and per-edge
bookkeeping in place. A useful next experiment is a generic fold over successful
transitions in Veil's extractor. The worker could consume each successor
directly, saving the intermediate list. Prove equivalence to the existing
ordered successes and failures, including the indices used to replay picks,
state constraints and early termination. Measure allocation and elapsed time
on the same searches and on a sparse, deep model.

For larger changes, derive a finite state encoding from field descriptions
and prove a left inverse before using an exact bitmap. Check the memory budget
before allocating and keep the ordinary map path for large or unsupported
domains. A generic lowering of supported guards and assignments could then
operate on groups of states, with a proof against the same transition fold.
Neither step should require a handwritten transition function for any model.
