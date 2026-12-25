# Verified native operations for Lace

**Use a shared Lean specification and separate backend proofs. Start performance work on
visited-state lookup.** We proved one small operation three ways on Veil's Lean 4.36
toolchain. The frontier scan using it was faster on sparse inputs, but accounted for
less than 1% of a seven-node EWD840 search. This experiment leaves both checkers and
Veil's dependencies unchanged.

The [follow-up on generic visited maps](../CachedMapShard/README.md) compares
four implementations in compiled Lace on two models and checks a native
cache operation inside both searches.

## What we proved

In Lace's parallel breadth-first search, each shard keeps the first new item for
each fingerprint. [`keptMarks` and `keptInOrder`](../../Veil/Core/Tools/ModelChecker/Concrete/MapReduce.lean#L576)
reconstruct the next frontier from the shard results. Each byte equal to **1** selects
an item. The resulting list has descending input indices followed by the old queue.
Changing this order can affect which worker finds a state first.

The leaf takes a 64-bit word and returns eight bytes. Each output byte is 128 if
the corresponding input byte equals 1, and 0 otherwise. Its arguments and result fit
in registers. Lean keeps ownership of the queue, state objects and log entries.

| File | Checked claim |
| --- | --- |
| [Spec.lean](Spec.lean) | `mask_byte` proves the arithmetic for all 64-bit inputs, including nonbinary bytes. A carry cannot cross a byte boundary. |
| [Lace.lean](Lace.lean) | `loadLE_packed` proves a bounded little-endian load. `selected_eq_keptInOrder` uses Veil's own theorem to prove exact list equality for packed full words and a scalar tail, including an arbitrary initial list. |
| [X64.lean](X64.lean) and [Arm64.lean](Arm64.lean) | Kraken `CallSpec` proves each function returns the mask under its layout and entry conditions, with zero extra stack space, preserved memory frame and the required saved integer registers. The models are [SysV AMD64](https://github.com/AeneasVerif/kraken/blob/f793705713f9de849ee92249018e55a7fe6f189d/Kraken/X64/SysV.lean) and [AAPCS64](https://github.com/AeneasVerif/kraken/blob/f793705713f9de849ee92249018e55a7fe6f189d/Kraken/AArch64/AAPCS64.lean). |
| [Clight.lean](Clight.lean) | For every input and valid caller continuation, CompCert4Lean's `step2` admits a terminating execution of a hand-written Clight AST returning the mask with unchanged memory and no events. This is an existence theorem. |

**Where the proofs stop.** Each backend independently meets the same word specification.
The [C source](mask.c) was transcribed into Clight by hand. There is no checked
parse or compiler run connecting it to either assembly implementation. Kraken models
the assembly before encoding and linking. The scripts assemble the text from the Lean
files and test the resulting code. The [FFI loads and trailing-zero operation](bridge.c),
the [loop enumerating set bits](Bench.lean), Lean compilation, runtime and linked
images remain outside the proofs. No assumption about concurrent writes is needed in
the register-only leaf.

## Measurements

Veil `5d18271a`, Lean 4.36.0, Linux x86-64 KVM guest. The table shows median
milliseconds to rebuild a list of selected entries from 262,147 synthetic queue items.
One warm-up and 15 rotating rounds per distribution, pinned to one logical CPU.
Times include Lean allocation, calls across the FFI and the final three scalar tests.
They exclude making the inputs, checking the result and traversing the output.

| Target fraction kept | Lace `keptInOrder` | Packed C | Packed x86-64 |
| ---: | ---: | ---: | ---: |
| 0% | 0.771 | 0.262 | 0.270 |
| 0.39% | 0.747 | 0.274 | 0.276 |
| 6.25% | 1.079 | 0.679 | 0.701 |
| 50% | 3.115 | 1.788 | 1.790 |
| 93.75% | 2.880 | 3.006 | 3.025 |
| 100% | 2.739 | 3.077 | 2.981 |

The two packed variants use the same Lean loop. Empty words skip eight tests.
Dense words still require a trailing-zero operation and a list insertion per hit.
The C leaf can inline into its wrapper. These measurements give little reason to
prefer handwritten assembly for speed. For actual binary marks, a direct word load
already supplies one set bit per match. A production specialization could prove this
invariant from `keptMarks_spec` and omit the equality computation entirely.

### Whole searches

We ran [EWD840](../../Examples/TLA/EWD840.lean) with `n := 6` (seven nodes), four
workers, threshold 20 and one substep. Both shipped variants explored 172,286 states,
generated 4,494,725 states including initial states, reached diameter 20 and found no
violation. After warm-up, seven alternating runs per variant gave these medians.

| Visited map | Checker elapsed time | Peak process RSS |
| --- | ---: | ---: |
| Default `TreeMapShard` | 1,146 ms | 129.9 MiB |
| `HAMTMapShard` | 1,071 ms | 130.0 MiB |

In a separate instrumented copy of the default checker, the 22 calls to the original
scan processed 179,347 marks. About 96% survived. The median scan total was 7.45 ms
against 1,086 ms elapsed over five runs. A second batch measured 5.82 ms against
1,037 ms. Even eliminating the entire scan would save under 1% on this instance.
The production runs above used the original scan throughout.

Exploratory Linux `profil` sampling of executable code across four runs per variant
put tree `contains` first (619 of 1,918 samples), and HAMT `containsNode` first
for the alternative (353 of 1,473). These are approximate instruction-pointer
shares, excluding shared libraries. They motivate measuring lookup on more protocols.

## What to build next

1. **Lace first.** Profile [successor checks](../../Veil/Core/Tools/ModelChecker/Concrete/MapReduce.lean#L50)
   and [per-shard merges](../../Veil/Core/Tools/ModelChecker/Concrete/MapReduce.lean#L498)
   on several models using [the existing benchmark runner](../../scripts/bench-model-check.py).
   Compare both maps and record throughput, peak memory, duplicate rate and trace replay.
2. Prototype an immutable, flat index of each shard's fingerprints, with Lean-owned log
   entries. Batch probes during expansion. `tag_candidates` in [Spec.lean](Spec.lean)
   proves the same leaf compares eight byte tags by XOR with the probe tags and
   `0x0101010101010101`. Every match still needs full fingerprint comparison.
   Prove empty-slot, collision, wraparound and capacity behavior against
   [`KeyShard`](../../Veil/Util/ShardedSetUInt.lean#L221) and
   [`MapShard`](../../Veil/Util/ShardedMapUInt.lean#L26). Keep the first log entry,
   label counts and frontier order. Fall back to the existing implementation on
   exhaustion. Include building and maintaining the index in timings.
3. Keep the existing safety assumptions explicit. [Lace's completeness theorem](../../Veil/Core/Tools/ModelChecker/Concrete/MapReduceLemmas.lean#L73)
   requires the state view to be injective on reachable states. Comparing all bits
   of a stored [63-bit or 64-bit fingerprint](../../Veil/Core/Tools/ModelChecker/Concrete/Core.lean#L26)
   preserves the existing behavior and cannot establish that assumption. An exact
   mode would need full-state equality on collisions or a proved injective encoding.
4. Before shipping, prove the buffer access and traversal, check the linked symbol in
   [Veil's compiled checker build](../../lakefile.lean#L135), and audit foreign calls
   as well as `unsafe` and `implemented_by`. Use a pure Lean fallback for interpreted
   runs and unsupported targets. Test duplicate-heavy layers and multiple worker
   counts as in [ParallelActionStats](../../VeilTest/Regression/ParallelActionStats.lean).
5. **Lasso later.** The [interned route](../../Veil/Core/Tools/LivenessMC/LivenessMC.lean#L293)
   maps whole states to IDs. Preserve full equality. A separate candidate is the
   [Streett internal-edge mask fold](https://github.com/verse-lab/Lasso/blob/221eed6f68db435a6336282cb78134ffa5bc0e6b/Lasso/SCC/StreettPruneFast.lean#L146-L180).
   Handle zero options, shifts at the word width and wider masks explicitly.
   No Lasso measurements or changes are part of this experiment.

## Lessons from other verified programs

* **Kim Morrison.** The [nauty assembly pilot](https://github.com/kim-em/nauty-verified/blob/main/experiments/kraken/README.md)
  proves a small search routine and a compiled caller, checks the extracted instructions
  and tests a deliberately changed immediate. Its speed depends on density and row
  length. The [main C development](https://github.com/kim-em/nauty-verified/blob/main/docs/trust.md)
  goes further than our Clight proof, recording concrete compiler equations and
  proving results about a fixed program in CompCert4Lean's x86 semantics.
  [`asm_extern`](https://github.com/kim-em/asm_extern/blob/af9b63b6a51ffe6e750cd2563cb1577ae729a13f/manual/Manual/Roadmap.lean)
  targets Linux x86-64 ELF on Lean 4.38.0-rc2. Its [object and image checks](https://github.com/kim-em/asm_extern/blob/af9b63b6a51ffe6e750cd2563cb1577ae729a13f/manual/Manual/Trust.lean)
  are a useful integration model. Direct Kraken proofs let us cover both ISAs on
  Veil's toolchain today.
* **Joachim Breitner.** [con-leche](https://www.joachim-breitner.de/blog/820-Riemann_con_leche)
  supplies the logical foundation. [con-ron](https://github.com/leanprover/con-ron#method)
  introduced a second Lean model with a representation suited to the target runtime.
  [con-agua](https://github.com/leanprover/con-agua#architecture) reuses that model
  and compiles a small language to Kraken x86 assembly with a verified compiler.
  Its [final theorem](https://github.com/leanprover/con-agua/blob/master/ConAgua/Final/EndToEnd.lean)
  specifies which return codes carry a claim. This is a useful pattern for bounded
  memory. The [published timings](https://github.com/leanprover/con-agua/blob/master/OVERVIEW.md)
  show roughly equal single-thread wall time for assembly and Rust on Init.

## Reproduce

From the Veil root with the usual dependencies installed, run the pieces independently.

```sh
lake build Veil
Benchmarks/KeptMarks/verify.sh
Benchmarks/KeptMarks/smoke.sh
Benchmarks/KeptMarks/bench.sh
```

* [verify.sh](verify.sh) downloads [Kraken](https://github.com/AeneasVerif/kraken/tree/f793705713f9de849ee92249018e55a7fe6f189d)
  and [CompCert4Lean](https://github.com/fanlong/compcert4lean/tree/6f29cd0db93a8e39076aba60a0e6603ddf2fc60b)
  into `.lake/kept-marks`. Set `KRAKEN_DIR` and `COMPCERT4LEAN_DIR` to reuse clean
  checkouts of those commits. The two Kraken syntax modules clash at this revision,
  so the script checks them separately. Only the Clight dependencies are built from
  CompCert4Lean. Its [license guide](https://github.com/fanlong/compcert4lean/blob/v4.36.0/LICENSE)
  distinguishes these modules from the combined compiler. Its verbose build logs an
  upstream `PANIC` registering class metadata in `Flocq/Core/FLX.lean:28` but completes.
  All seven theorems pass the audit allowing only `propext`, `Classical.choice` and
  `Quot.sound`. In temporary copies, replacing the final repeated `80` byte with
  `40` broke all three backend proofs.
* [smoke.sh](smoke.sh) uses Linux Clang, LLD and QEMU user mode for the other ISA.
  [smoke.c](smoke.c) compared C and assembly against a scalar loop for all 256 binary
  patterns and one million deterministic words per target. Both native x86-64 and
  emulated ARM64 passed. The ARM64 leaf also cross-assembled to Mach-O. Native ARM
  performance and the macOS benchmark remain untested.
* [bench.sh](bench.sh) builds the native benchmark with Veil's linker. It compares
  the ordered output including an existing suffix for 41 lengths and 256 seeds,
  then checks each timed input. On Linux, use `taskset -c 3 Benchmarks/KeptMarks/bench.sh`
  to reproduce the affinity used above if CPU 3 is available.

For the Linux profile, generate a temporary copy of the EWD840 instance and pass the
reported `build_folder` to [profile.py](profile.py). It rebuilds a temporary copy of
the generated C with timers around the specialized fold. The matching rule depends
on Lean 4.36 code generation. Add `(seenSet := HAMTMapShard)` to the check for the
alternative map. Run the reported uninstrumented binary with arguments `4 20 1`
and keep stdin open during the search.

```sh
d=$(mktemp -d)
sed 's/{ n := 3 }$/{ n := 6 } {} (parallelCfg := some { numSubTasks := 4 })/' \
  Examples/TLA/EWD840.lean > "$d/Case.lean"
lake env lean -R "$d" -Dveil.modelChecker.buildOnly=true \
  -Dveil.modelChecker.maxStoredBuilds=0 -Dveil.modelChecker.maxStoredCheckers=0 \
  "$d/Case.lean" | tee "$d/build.log"
folder=$(sed -n 's/^VEIL_BUILD_ONLY //p' "$d/build.log" | \
  python3 -c 'import json, sys; print(json.load(sys.stdin)["build_folder"])')
python3 Benchmarks/KeptMarks/profile.py "$folder"
```
