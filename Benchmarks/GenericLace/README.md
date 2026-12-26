# Generic native Lace

The same [engine](engine.c) runs Simple, Dining Philosophers and Paxos. The
model supplies initial states and ordered expansions. The engine owns both
frontiers, the visited bitmap, the stopping policy, counters and replay.
Every search starts from initialization at runtime. There is no stored
graph, answer, fuel threshold or table of local Paxos transitions.

Use [`#model_check assembly`](../../docs/ModelChecker-Guide.md#generating-an-assembly-proof-task)
to run the assembly FIFO with [compiled Veil actions](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compiled/README.md)
and generate a proof workspace. [Flip](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Example)
provides a complete solution for both architectures. Run
`python3 Veil/Core/Tools/Assembly/test.py` from the repository root
to check both solutions and exercise rejected submissions.

Kraken verifies the **sequential assembly checker** described below.
Its model contract allows a disjoint private stack or cache via
`implements_lace_with_private`. The default C adapter still needs its
own proof of this contract. The assembly examples supply register-only
providers and prove their implementation of the captured model.
The parallel C benchmark uses a different memory layout and scheduler.

## Comparing the three versions of each checker

| Checker | Compiled Lean reference | Same search algorithm | Alternative with a semantic proof |
| --- | --- | --- | --- |
| [Lace on Flip](Fast/README.md) | Sequential bounded search | [Assembly FIFO](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Example) with a discovery log | [Register walk](Fast/Walk.lean) with a one-edge trace |
| [Lasso on Rotor](../GenericLasso/Compare/README.md) | Interned DFS and Streett fairness | [Hybrid DFS](../../Veil/Core/Tools/LivenessMC/Assembly/Interned/EndToEnd.lean) with assembly control, actions, predicates and mask merging | [Generic assembly FIFO and cycle monitor](../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/README.md) |

Run the comparisons from the repository root on Linux. Each command
builds the example and checks the linked functions before timing them.

```sh
python3 Benchmarks/GenericLace/Fast/test.py
python3 Benchmarks/GenericLasso/Compare/run.py
```

The same-algorithm versions preserve the complete result,
including the exact witness, counts and, for Lace, picks. The Lasso
implementation is a hybrid. Lean still performs interning, stack and
component operations, pruning and reconstruction.

The last column uses [Lace's safety contract](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Semantic.lean)
and [Lasso's temporal contract](../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/TemporalResult.lean).
A successful result must establish the property and a failure must exhibit
a real violation. Each implementation supplies a sufficient budget. Neither
contract fixes a traversal, an explored count or a particular witness.
[ReferenceSound](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/ReferenceSound.lean) and
[`interned_sound`](../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/TemporalResult.lean) connect
the reference checkers to those specifications. All searches compute
successors on demand. The microbenchmarks compare these implementations
on the two examples. Speed on other models can differ.

The [temporal guide](../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
explains how to generate Lasso tasks for a new model. The generic
cycle search needs only one machine operation from a plug-in, an indexed
product edge. [Rotor](../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/Example) and
[Branch](../../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/Branch) use identical checker bytes.
Their different plug-ins implement the actions and property tests.
With `--scc`, the [linear-space Tarjan engine](../../Veil/Core/Tools/LivenessMC/Assembly/SCC/README.md)
uses those same plug-ins. It checks a rank certificate or a walk and has
separate kernel proofs of completion for small instances.
The [Paxos benchmark](../GenericLasso/Paxos/README.md) compares its
search and validation times with compiled Lean Tarjan.
The Flip register walk and the optional `--custom-monitor` example are
model-specific experiments.

To check the linked proofs and rejection cases on both architectures, run

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Interned/test.py
python3 Veil/Core/Tools/LivenessMC/Assembly/SCC/test.py
python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/test.py
python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/test.py
```

## Verified sequential checker

The assembly performs one breadth-first search. It returns a verdict, a
failing key, and the first-discovery log in the caller's marker array.
On a violation Lean walks that log and re-executes the model along the
counterexample path. It never searches the state space a second time.

[Specification.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Specification.lean) compares the decoded output to
[`m.check`](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/LaceSpec.lean), which calls sequential
Lace's `Search.boundedResult`. The equality covers the complete result,
including the trace, failing step and optional picks. The three
equivalences independently specify the verdict register.

```lean
def MatchesLace (m : Model ρ σ κ) (count : Nat) (returns : Word → Output → Prop) : Prop :=
  ∀ fuel : Word, ∃ out : Output,
    returns fuel out ∧
    decode m count out = m.check fuel.toNat ∧
    (out.code = 0 ↔ m.check fuel.toNat = none) ∧
    (out.code = 1 ↔ ∃ key reason trace picks,
      m.check fuel.toNat = some (.foundViolation key reason (some trace) picks)) ∧
    (∀ n, out.code = n + 2 ↔
      m.check fuel.toNat = some (.noViolationFound n .exploredAllReachableStates))
```

The [linked theorems](LinkedFifo.lean.in) make two claims about the **same
program**. Its encoding equals the bytes of the entire `lace` function
extracted from the ELF, and calling it under Kraken satisfies `MatchesLace`.
Here is the x86-64 build for the three-step failure.

```lean
theorem linked_deep :
    letI := faultLayout 0x202aa8
    let initial := Deep.roots.map Deep.pack
    encoding (prog faultCode) = some faultBytes ∧
    MatchesLace Deep.model initial.length (Returns (prog faultCode) Example.keys initial) := by
  letI := faultLayout 0x202aa8
  have call := implements_lace faultCode Example.faultValid Deep.member Deep.fits
    Deep.implements faultProvider
  exact ⟨by decide +kernel, call.matchesLace (legalEntry _ Deep.small)⟩
```

The address and `faultBytes` come from this build. Inspect `Returns` for
[x86-64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CallX64.lean) or [ARM64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CallArm64.lean). Legal inputs exist and
every legal invocation of `lace(fuel, boundary, markers, roots, count)`
executes through `ret` with the same result. The call respects the ABI
and preserves the initial array and the caller's disjoint memory.

| Verdict (`rax` / `x0`) | Key (`rdx` / `x1`) | Meaning |
| --- | --- | --- |
| 0 | 0 | Exhausted fuel, including at the final empty-queue check |
| 1 | Failing key | Lace found a violation with a counterexample |
| n + 2 | 0 | All reachable states explored, n distinct discoveries |

### Recovering a counterexample

The visited array still uses one 64-bit word per key. Zero means unseen.
Each first discovery writes exactly once. A duplicate leaves the word
unchanged, even when it came from a different pick or action.

| First discovery | High 40 bits | Low 24 bits |
| --- | --- | --- |
| Initial state at zero-based index `i` | 0 | `count - i` |
| Child of a previously dequeued state | Parent key | Zero-based index among the parent's successful transitions |

Both indices refer to the enumeration **after** applying state constraints.
Initial entries count backwards because the seed loop already holds the
remaining input length. A row index counts all successes, including
duplicates. It can distinguish two different choices of the same action.

[Recovery.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Recovery.lean) supplies a lookup function over these words
to Lace's [`retrace`](../../Veil/Core/Tools/ModelChecker/Concrete/TraceRecovery.lean).
Starting from the failing key it reads one marker per state on the path.
The forward pass reconstructs the selected initial state, each label and
successor, and any failing assertion step. It uses Lace's pick helpers,
which distinguish a missing pick list from a known empty list. This work
includes enumerating initial states and transitions at path states. The
decoder needs neither an inverse to the state encoding nor a collision-free
fingerprint assumption.

[History.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/History.lean) relates each recorded path to the original
Lace log. [Correspondence.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Correspondence.lean) proves that each
pending state has such a path and that the reported key identifies the
same violation. [Decode.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Decode.lean) proves exact equality to Lace
for all input budgets. In particular, the backwards walk terminates on
every failure log produced by the verified checker. The decoder assumes
such a log. Arbitrary external words could contain a cycle.

### Reusing the loop proof

`MatchesLace` leaves the implementation open. To reuse the verified loop,
prove the following hypotheses for the model and its assembly routine.
[CallX64.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CallX64.lean) and [CallArm64.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CallArm64.lean) each
prove this theorem.

```lean
theorem implements_lace {m : Model ρ σ κ} {pack : σ → W} {rows : Rows} {roots : List σ}
    {keys : List W} (valid : Valid keys rows) (member : roots.map pack ⊆ keys)
    (small : (roots.map pack).length < 2^24)
    (impl : ImplementsRows m pack rows roots)
    (model : ∀ t, Provider (driver provider t) keys rows) :
    LaceCall provider keys (roots.map pack) m
```

`LaceCall.matchesLace` combines this result with a witness that a legal
call exists. The provider can be handwritten, generated by an LLM or
produced by any compiler.

### Initial states

The caller supplies the packed keys of **all** initial states in Veil's
enumeration order after state constraints. Pass the original length,
including repeats. The assembly reads the array once from left to right
and leaves it unchanged. It prepends each first occurrence to the queue,
just like [sequential Lace](../../Veil/Core/Tools/ModelChecker/Concrete/SequentialLemmas.lean).
For example, `[A, B, A, C]` gives the initial queue `[C, B, A]`. Later
successors are appended. All initial states share one visited set and
one fuel budget. Initialization consumes no search fuel.

An empty array is valid. With zero fuel Lace reports exhaustion. With
positive fuel it observes an empty queue and reports zero discoveries.

The queue is a zeroed array of `count + keys.length` words. Pass a pointer
to slot `count` as `boundary`. Each new initial representative decrements
the head and fills a slot to the left. The tail starts at the boundary
and advances to the right as actions discover more keys.
[Seeds.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Seeds.lean) proves that the input, unused slots and caller's
memory survive the scan, including when there are more initial entries
than distinct keys.

### Model and memory obligations

* [ImplementsRows](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Refine.lean) requires the exact ordered initial list,
  satisfied assumptions and the standard fail-fast policy for invariant violations,
  assertion failures and deadlocks. On reachable states, equality of packed
  keys must agree with equality of Lace fingerprints. Each row either
  reports a violation or lists every constrained successor key in order,
  including duplicates. A terminating state can have an empty row.
* [Valid](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Protocol.lean) requires a finite closed domain of distinct keys
  below 2⁴⁰, excluding 0 and 1. Each successful row and the initial list
  must have fewer than 2²⁴ entries. These bounds ensure that parent keys
  and indices fit in a word. The executable computes successors on demand.
* Supply one zeroed marker word at `markers + key` in **bytes** for every
  key. All input, queue and marker words are 64 bits and must be
  disjoint. [Arena.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Arena.lean) accounts for every load and store.
  [LegalX64.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/LegalX64.lean) and [LegalArm64.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/LegalArm64.lean)
  give explicit legal entry states for distinct aligned offsets below
  2⁴⁰ and fewer than 2⁴⁰ keys and initial entries. These witnesses live in
  Kraken memory. The execution theorem permits any legal placement.
* [Provider](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Protocol.lean) specifies a routine entered at `lace_next`.
  Given a key and zero-based cursor, jump to `lace_accept` with the next
  key, 0 at the end of a row, or 1 on failure. Preserve the live registers
  and memory specified by [CodeX64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CodeX64.lean) or [CodeArm64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CodeArm64.lean).
  Inputs are `r9, r10` with output `rax` on x86-64, and `x5, x6` with
  output `x7` on ARM64.

[Explore.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Explore.lean) proves the search by induction on the input
list, fuel and remaining successors. [DriverX64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/DriverX64.lean) and
[DriverArm64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/DriverArm64.lean) prove the instruction sequences for
initialization, dequeue, duplicate detection, enqueue, stopping and return.
The same proofs apply to every provider meeting the obligations above.

### Checking the linked programs

[Example.lean](Example.lean) defines the four-Boolean Veil model
`ToggleRotate` with two actions and a switchable safety check. The
instances use a proved injective fingerprint in place of Veil's default
opaque hash. [ExampleX64](ExampleX64.lean) and
[ExampleArm64](ExampleArm64.lean) prove both model routines, including
their branches and bit operations. Two Boolean picks enumerate
`[128, 136, 152, 128]`. The initial queue is `[152, 136, 128]`. The safe
instance discovers 16 states and finishes with fuel 17. With the check
enabled, the first expansion finds a violation at key 152. A third
instance has no initial states and uses the same binary as the safe one.

[Deep.lean](Deep.lean) runs the failing binary with two identical roots
produced by different Boolean picks. At fuel 3 the search exhausts its
budget. At fuel 4 it finds `128 → 136 → 144 → 152` via toggle, rotate,
toggle. The recovered pick is the first one, `a = true`.

```sh
g=Benchmarks/GenericLace
d=.lake/generic-lace
python3 "$g/fifo-build.py" X64 "$d/fifo-x64"
Benchmarks/verify-native.sh GenericLace --fifo "$d/fifo-x64"

# On x86-64 with an AArch64 GCC sysroot and qemu-aarch64 on PATH
SYSROOT="$SYSROOT" python3 "$g/fifo-build.py" Arm64 "$d/fifo-arm64"
Benchmarks/verify-native.sh GenericLace --fifo "$d/fifo-x64" --fifo "$d/fifo-arm64"
```

Each build assembles the quotations and links them with a C test harness.
The harness compares the result, queue, markers and input with an
independent BFS for every list of length zero through three over 16 keys,
the Veil enumeration and three 49-entry lists. Each list runs with fuel
0 through 17 and the maximum word. The generic search theorem covers
every valid input list. The theorems about `m.check` use the lists
generated by their respective Veil models.

When the executable can run, `fifo-build.py` also invokes `fault --deep`.
This mode calls the assembly once and prints the two result words and
the markers to `deep.words`. The verification script runs the Lean
[decoder test](ReadTrace.lean) on that output, checking the precise
state and action sequence, the safety clause and the picks. This is a
runtime test separate from the proofs over all fuel budgets.

For each supplied directory, [fifo-linked.py](fifo-linked.py) extracts the
entire `lace` function from the executable load segment of each ELF.
[LinkedFifo.lean.in](LinkedFifo.lean.in) checks the literal bytes against
the encoding of the proved program at the extracted address. This covers
the loop, all branches, the model code and return. The ELF reader and
the correspondence of the [x86-64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/EncodingX64.lean) and
[ARM64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/EncodingArm64.lean) encoders to hardware remain trusted. The Lean
proof uses Kraken instruction semantics. It does not verify the OS loader,
the C harness or a general binary decoder.

## A 100-million-state sequential benchmark

[ToggleRotate100](Scale/ToggleRotate100.lean.in) starts at zero. It can
toggle the low bit of a 27-bit word or rotate it left one bit when the
result is below 100,000,000. The safety property checks this bound.
Every number in range is reachable. To construct a positive target
`x`, first reach `x / 2` rounded down. Rotating that value doubles it
without wrapping, then a toggle supplies the low bit when `x` is odd.
Neither action leaves the range. There are exactly 100,000,000 toggles
and 82,891,136 enabled rotations.

Run on x86-64 Linux with Clang and GNU binutils. Pick an available CPU.
Allow about 8 GiB for the compiled Lace process, plus system headroom.

```sh
lake build +Veil
taskset -c 5 python3 Benchmarks/GenericLace/Scale/run.py
```

[The runner](Scale/run.py) builds two executables from the same model.
One uses `#model_check compiled` with sequential search. The other
[enumerates and packs initial states in Lean](Scale/Main.lean.in),
calls the x86-64 FIFO through a [C bridge](Scale/bridge.c), and runs
the same Lean `decode` as the proof. Each invocation starts a fresh
process, generates successors as it visits states, and writes a JSON
verdict. The runner checks both verdicts and reports launch-to-exit wall
time and peak resident memory. Builds and action tests are outside the
timer. Use `--native-only` to skip the stock checker or `--build-only`
to skip execution. Outputs go to `.lake/generic-lace/scale/`.

On one pinned CPU of a 16-vCPU x86-64 Linux VM with Lean 4.36.0, both
executables reported 100,000,000 states and no violation. The ratio of
median wall times was 54.7×. Each sample started a new process.

| Executable | Runs | Median | Range | Peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Sequential `#model_check compiled` | 2 | 183.94 s | 181.63–186.25 s | 7.14 GiB |
| Compiled Lean calling x86-64 Lace | 5 | 3.36 s | 3.16–4.43 s | 1.55 GiB |

The generic loop comes from [CodeX64](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/CodeX64.lean). The
[27-bit actions](Scale/actions.s) and the C bridge remain unproved.
Before timing, [an independent test](Scale/check.c) compares the model
code against integer arithmetic on all 27-bit inputs. It checks every
legal state's ordered successors and row terminator, plus the safety
failure for each out-of-range word. The runner checks that the action
bytes in the test and measured executable are identical. The test
passes no data to either checker.

This model has cheap actions and a dense key space. The native run
reserves eight bytes each for a queue slot and a marker per state.
The stock checker uses its usual hash map and queue. Both searches
finish safely, so this benchmark measures no counterexample recovery.

The [experimental compact loop](Scale/Compact/README.md) tests smaller
queue and marker entries for models with bounded branching. It has a
different ABI and remains outside the assembly proof workflow.

## A matched comparison of the C implementations

How expensive is it to select model code at runtime? [compare.py](compare.py)
builds the same [engine.c](engine.c) twice. One binary calls through the
model descriptor. The other binds the expansion call directly to
`paxos_four`. They link the **same object files** for the model, bitmap
operation and driver, without link-time optimization. Both compute the same
successor rows, visit the same bitmap, retain the same two FIFO layers,
replay on failure and use the same parallel scheduler.

Four-ballot Paxos on a 16-vCPU x86-64 Linux VM with Clang 19.1.7,
`-O3 -march=native`. Each cell gives median elapsed seconds and the full
range of five fresh processes. Runs alternate binding order on the same
CPU set. They include startup, allocation, thread creation and cleanup.
Every process checked 17,436,705 states and counted 99,029,628 ordered
successes, including 81,592,924 duplicates and 26,582,688 self-loops.

| Total workers | Runtime callback | Direct call |
| ---: | ---: | ---: |
| 1 | 2.245 (2.160–2.422) | 2.223 (2.170–2.268) |
| 4 | 1.415 (1.339–1.493) | 1.392 (1.362–1.425) |
| 8 | 0.827 (0.762–0.903) | 0.819 (0.775–0.845) |
| 16 | 0.611 (0.586–0.634) | 0.647 (0.631–0.691) |

The distributions overlap at every worker count. This tests the dispatch
mechanism only. Inlining model code or changing state layout would require
a separate experiment.

The older [specialized Paxos checker](../Paxos/README.md) also searches in
breadth-first order, but it uses a [Paxos-specific proof argument](../Paxos/FirstDiscovery.md)
to predict first discoveries from each path. That removes the bitmap and
most candidate processing. It also builds small per-ballot and event
lookup tables. Its timings cannot isolate the cost of a generic interface.
Neither build above uses its first-discovery filter or lookup tables.

## What the engine needs from a model

[Engine.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Engine.lean) gives the decoded contract. For a fixed
`#lace_spec` instance, prove two equalities after state constraints.

* `initial ()` returns the violated assumption names and ordered initial states.
* `expand s` returns invariant violations, the termination flag, ordered
  labelled successes and ordered assertion error IDs. It must agree on
  states reachable from the filtered initial states. An inductive invariant
  containing those states also suffices.

The order includes repeated choices. It fixes the first parent and the
index used to recover the witness. The semantic engine uses the model's
fingerprint and label table. Only failure replay needs the original
transition and pick sources. The following theorem holds for every model,
callback implementation meeting those obligations and natural fuel value.

```lean
theorem check_eq (api : Callbacks σ κ) (h : Correct m api) (fuel : Nat) :
    check m api h fuel = m.check fuel
```

`run_eq` additionally equates the complete sequential context, including
the FIFO, discovery log, statistics and violations. `none` means exhausted
fuel. The final empty-queue observation consumes a step.

[Link.lean](../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Link.lean) defines the machine-level obligations. The owner
fixes the ISA, entry points and memory formats. Each provider proves two
Kraken calls in the same linked program, with arbitrary internal code.
The generic engine must implement its own call specification for any closed
provider satisfying those calls. Given both proofs, `Binary.link` obtains a
decoded native report function `out` for which

```lean
∀ fuel answer, Replays m (out fuel) answer ↔ answer = m.check fuel.toNat
```

This conditional composition theorem uses a different interface from the
verified sequential checker above. It requires a log lookup on completion
for Veil replay. Proving a machine implementation of this full report
interface remains open.

## C implementation and limits

[engine.h](engine.h) defines a bounded C interface. Initial states and
successor runs each have a capacity of 256. A run holds one label, one
state and the number of consecutive identical successes. Each state must
fit in a canonical key of at most 32 bits. The bitmap requires one bit per
possible key. Sparse or wider states need another visited-set backend.
Allocation errors, out-of-range keys and overflows are reported as errors.

A worker expands a contiguous batch of parents. It counts every edge and
sends the coordinator one key for each non-self run. The coordinator
commits batches in order, even when workers finish out of order. It alone
touches the bitmap and appends a key only on first discovery. Small
frontiers use the calling thread. Multiple workers require pure, reentrant
callbacks because work after a violation can be discarded. The worker
count includes the coordinator.

On a violation the search reruns through the failing step with a parent
log. Re-expanding ancestors gives each first label and its original index
among successes. The observable result uses the default fail-fast policy
and reports packed states, labels and indices. The executable omits general
depth policies, external cancellation, the full Lean log and pick values.
Its exact keys also need a proof of correspondence to Lace fingerprints.
In particular, collisions of the stock fingerprints can change discovery
order or counts. The C executable does not yet satisfy the full report
contract by construction.

## Proof coverage of the C benchmark

* [Bitmap.lean](Bitmap.lean) proves bounds, membership and insertion.
  [Compact.lean](Compact.lean) proves that reducing positive runs to one
  candidate each and skipping self-loops preserves the entire bitmap and
  ordered discoveries for a previously seen parent.
* [MarkX64.lean](MarkX64.lean) and [MarkArm64.lean](MarkArm64.lean)
  prove the actual load, bit test, store and return with the System V and
  AAPCS64 calling conventions. [Mark.lean](Mark.lean) connects this word
  operation to discovery for any key, given the right address and mask.
* For Simple and Philosophers the build lowers Veil actions to 13 assembly
  functions. Kraken checks the calls. [Adapter.lean.in](Adapter.lean.in)
  proves the decoded initial states, invariants, actions and final Lace
  result for all fuel values. [linked.py](linked.py) extracts the linked
  functions from executable ELF segments. The verifier regenerates the
  proofs and checks byte equalities for those functions and `lace_mark`.
  ELF extraction and the correspondence of the fixed instruction encodings
  to Kraken syntax are trusted.
* The C engine, adapters, threading, allocator, model packing and
  [Paxos actions](paxos_model.c) are tested. The proofs above do not verify
  the full executable. The separate Paxos consistency assembly proof
  applies to a different build.

## Reproduce

From the repository root with Lean, Python 3, Clang and LLD installed on Linux

```sh
g=Benchmarks/GenericLace
d=.lake/generic-lace
"$g/build.sh" "$d/lace" -march=native
"$d/lace" philosophers
"$d/lace" paxos-4 --workers 8
"$d/lace" paxos-unsafe --fuel 6818
python3 "$g/test.py" "$d/lace" --full --workers 1 4
python3 "$g/differential.py" --workers 1 4 8 16
python3 "$g/compare.py" "$d/lace" --workers 1 4 8 16 --rounds 5
Benchmarks/verify-native.sh GenericLace "$d/lace"
```

Choose worker counts available on the host. The last command builds the
pinned Kraken outside Veil's Lake graph. With no executable argument it
checks the generic theorems and Lean examples. Keep each binary's adjacent
`.d` directory for the linked checks.

For cross-testing on x86-64 with an AArch64 GCC sysroot and QEMU user mode

```sh
"$g/build.sh" "$d/lace-arm64" --target=aarch64-linux-gnu \
  --sysroot="$SYSROOT" --gcc-toolchain="$SYSROOT/usr" -static
python3 "$g/test.py" "$d/lace" --arm64 "$d/lace-arm64" --full --workers 1 4
Benchmarks/verify-native.sh GenericLace "$d/lace" "$d/lace-arm64"
```
