# Paxos action execution

This benchmark checks assembly functions against the four actions extracted
from [the original Paxos model](../../../../Examples/TLA/Paxos.lean). The same
binaries work for different acceptor, value and ballot counts. No transition
table or prior-vote summary is an input.

## Verified Lace result

Start with [`paxos_lace`](LinkedPaxos.lean.in). The same proof template is
checked against the linked instructions for x86-64 and ARM64. Given the
ABI layout and enough storage, execution from the Lace entry reaches the
return instruction with a nonzero result. Its meaning is

```lean
code ≠ 1 ↔ ∀ s, (Runtime.model a v n).reachable s → holds s
```

Here `holds` is the conjunction of **Consistency** and **TypeOK** from
the original model. On success the two return registers contain the number
of distinct reachable states plus two and a zero violation key. See the
machine postcondition in [ChecksSafety](Safety.lean.in).

The executable has three runtime model parameters. [Instance.lean](Instance.lean)
proves that the mask order, minimal majorities, slots, labels and buffer
bounds agree with the Veil instantiation using `Fin`, `MinQuorum` and
`OrdList`. It also proves quorum intersection for every positive acceptor
count. [SnapshotEquality.lean](SnapshotEquality.lean) proves that reachable
states are equal exactly when their packed snapshots agree. [Discovery.lean](../../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Snapshots/Discovery.lean)
assigns logical names in FIFO discovery order in the proof. Only the initial
snapshot is present when the search starts.

## Running the checks

From the repository root on Linux, run the native target with

```sh
python3 Benchmarks/AssemblyActions/Paxos/Native/check.py
```

On x86-64 Linux, use the following command for both targets. The sysroot
needs AArch64 Linux C headers, static libc and GCC runtime objects under
`usr/`. The QEMU option defaults to `qemu-aarch64` on PATH.

```sh
python3 Benchmarks/AssemblyActions/Paxos/Native/check.py \
  --arm-sysroot /path/to/arm64-sysroot --qemu /path/to/qemu-aarch64
```

The driver builds the Veil example, links each architecture's assembly to
[Test.c](Test.c) and runs the resulting binary. It then extracts the three
function images from that same ELF file. Lean checks the instruction encodings
against those bytes and proves the ABI calls in Kraken. The audit rejects
dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The output
prints the build directory containing the binaries and rendered proof files.

## Running the linked checker

The same driver also produces `X64Full/paxos` and `Arm64Full/paxos`
under the printed build directory. The arguments specify the number of
acceptors and values, the Veil `maxBallot` parameter, the state capacity
and the arena size in MiB. For example, from that directory run

```sh
X64Full/paxos 3 2 1 10000 8
```

[Run.c](Run.c) allocates storage, enumerates the independent runtime
parameter domains, initializes the first snapshot via `paxos_maps`
and `lace_intern`, and calls Lace. The entire search runs in assembly.
The model controller ([x86-64](X64/model.s), [ARM64](Arm64/model.s))
checks the two invariants and expands each parent once. It then
materializes one child at a time for the shared snapshot interner.
Each snapshot contains the message count, all acceptor map entries and
the ordered message array. The executable reports exhaustion separately
from an invariant violation. The time it prints excludes setup.

[Reference.lean](Reference.lean) independently enumerates the original
model from its initial states. [protocol.py](protocol.py) compares the
number of distinct states for four runtime configurations, including
3,921 states for the command above. It also checks both forms of
exhaustion. [Execution.lean.in](Execution.lean.in) proves `linked_model`
using the Kraken step relation for the complete assembly program,
including the controller and FIFO. The generated `LinkedImage.lean`
checks that each function has the same directives, labels, addresses
and instruction sizes in that image as in its standalone proof. The theorem covers initialization, the two
invariants, the ordered list of labeled successors and construction
of each successor. The generic interner has its own `linked_table`
theorem.

[ControlResponse.lean.in](ControlResponse.lean.in) proves how the assembly
controller uses these calls for one request. It checks both invariants on
a new parent and expands its changes once. Subsequent requests read the
same changes from scratch memory. The controller either reports a failed
invariant, reports the end of the sequence, or writes a complete destination
snapshot in the shared interner format. This proof assumes the four
model function contracts and sufficient space for scratch and destination
buffers.

[ControlEffects.lean.in](ControlEffects.lean.in) proves `linked_response`
by discharging all four contracts against the linked routines. Its input
state uses the parameters and current snapshot of the original Veil model.
It proves that the failure branch agrees with `Paxos.Invariants` and that
the result at each index agrees with the corresponding entry in
`Paxos.enumerableTransitionSystem.tr`. An initially empty cache satisfies
`Fresh` whenever the parent address is nonzero.

[ControlLink.lean.in](ControlLink.lean.in) proves `linked_query` for one
complete request, beginning at the Lace FIFO and returning to it. Its
[reply](ControlDispatch.lean.in) uses the Veil invariant and the ordered
transition at the requested index. The wrapper looks up the current
parent from the table, executes the model, interns any successor, and
restores the FIFO registers. The theorem preserves every disjoint caller
frame. It assumes a valid runtime and parent, a cursor no further than
the end of the row and sufficient storage. It includes a collision-safe
interner lookup for both duplicate and newly discovered states.

[ControlSequence.lean.in](ControlSequence.lean.in) connects successive
requests to the generic online search. It preserves the model cache and
the unused part of the arena through both insertion and reuse.
[ControlLayout.lean.in](ControlLayout.lean.in) accounts for the domain
descriptors across calls. [ControlInitial.lean.in](ControlInitial.lean.in)
establishes the starting storage invariant with one root and an empty cache.
The C launcher, memory allocation, loading and printing the result are
outside the instruction proof.

## Lasso with Paxos assembly actions

The Paxos example declares safety invariants. The temporal benchmark
checks **□ TypeOK**, using the same state predicate on every step.
It has no action atoms or fairness clauses. The source protocol and its
action definitions stay unchanged.

[`paxos_lasso`](LassoExecution.lean.in) verifies the three individual
model functions in the Lasso executable. The specification covers the
initial state, the source atom from `paxos_maps`, every ordered change
from `paxos_expand`, and the slots and sorted messages of every successor
from `paxos_maps` and `paxos_insert`. The two assembly targets use the
same proof. It applies to states violating TypeOK as well as good states.

[TypeOKMonitor.lean](TypeOKMonitor.lean) proves that the two-state monitor
accepts precisely paths with a TypeOK violation. Its `Matches` predicate
connects kernel results to Veil's exact Lasso product row and updated
intern table, including duplicate edges and deadlock stuttering.
[Finite.lean](Finite.lean) discharges finite reachability and instantiates
the Lean checker's success and witness theorems. The finite domain is
used only in the proof.

**Proof boundary.** The [generic interned Lasso proof](../../../../Veil/Core/Tools/LivenessMC/Assembly/Interned/Outer/README.md)
and the model proofs cover separate instruction sequences. No theorem
yet establishes the combined program's `Start` predicate for the C
caller. [Lasso.c](Lasso.c) prepares descriptors and buffers, invokes the
kernels in order and marshals packed snapshots. [Standalone.c](Standalone.c)
also assigns IDs via `lace_intern`, writes product records and calls the
search. These C operations and the Lean FFI are trusted. A byte match
checks which code ran and leaves these caller obligations open.

### Build and compare binaries

Run the following from the repository root. Set `PAXOS_PROOF` to the
directory printed by [check.py](check.py). Set `LASSO_PROOF` to the
directory printed by the [interned Lasso proof build](../../../../Veil/Core/Tools/LivenessMC/Assembly/Interned/Linked/check.py)
for the same targets. Use a full proof build for both.

```bash
src=Benchmarks/AssemblyActions/Paxos/Native
bin=.lake/veil-assembly/paxos-lasso
proofs=(--proof-dir "$PAXOS_PROOF" --lasso-proof-dir "$LASSO_PROOF")
python3 -B "$src/lasso.py" "${proofs[@]}"
LEAN_NUM_THREADS=1 "$bin/LassoMain" 3 3 2
LEAN_NUM_THREADS=1 "$bin/LassoMain" --lean-search 3 3 2
python3 -B "$src/lasso.py" --test "${proofs[@]}"
"$bin/LassoTest" --full
```

The two searches above share [the same model callback](LassoModel.lean).
The default uses the assembly search from `#temporal_check assembly`.
`--lean-search` uses `Lasso.InternNat.checkFair` with the assembly model.
For a fully compiled Lean baseline use the original model and its
compiled actions, as described in the [benchmark results](Benchmarks.md).

The standalone runner works without a target Lean runtime. On an x86-64
host, supply the ARM64 sysroot and QEMU to run both targets. Omit those
two flags for the host alone.

```bash
out=.lake/veil-assembly/paxos-standalone
python3 -B "$src/standalone.py" --out "$out" "${proofs[@]}" \
  --arm-sysroot "$SYSROOT" --qemu "$QEMU" --full
"$out/X64/lasso" 3 3 2 400000 400
"$QEMU" "$out/Arm64/lasso" 3 3 2 400000 400
```

The optional proof directories enable byte comparisons. The scripts
check the three Paxos functions, Lasso's complete image and the relative
offsets and bytes of all exported Lasso routines. The standalone script
also checks the snapshot interner. `--test` runs small cases, capacity
and arena exhaustion, and a deliberately bad root. `--full` adds the
362,361-state run. The standalone runner reports a violation as a failed
benchmark and does not print a witness. [LassoTest.lean](LassoTest.lean)
compares source TypeOK, ordered successors and search results against
the original model on the host.

### Parameters and optional filtering

The first three arguments are the positive acceptor and value counts
and Veil's `maxBallot`. The standalone executable also takes state
capacity and arena MiB. With `b = maxBallot + 2`, `a` acceptors, `v`
values, `q` minimal quorums and `m` current messages, the per-parent
row bound `b + b*v*2^a*q + 2*a*m` must be below `2^24`.

Both Lace and Lasso use the same Phase 2a check inside `paxos_expand`.
Before enumerating values, quorums and selections, the assembly skips
ballot zero, ballots already proposed and ballots without Phase 1b replies
covering a quorum. It reads only the current parent's messages. When a
quorum qualifies, enumeration starts at the first quorum and still checks
every choice, including the prior-vote condition.

[Fresh](Fresh.lean.in), [Cover](Cover.lean.in) and [Coverage](Coverage.lean.in)
prove these instructions against [the ordered-list equality](Filter.lean)
on both architectures. The first selection provides the acceptor keys.
The check ignores its membership bits. All selections must list the same
keys in the same order, as [proved for every Veil codec](ExpandLink.lean.in).
This scan requires no bit mask.

The optional `--filtered` Lasso build under `filtered/` also filters labels
in the [C adapter](Lasso.c) before calling the assembly. It uses 64-bit
reply masks. [RuntimeFilter.lean](RuntimeFilter.lean) relates these masks
to the same filter. Constructing this shorter label list in C adds a trust
assumption. The default build needs no C filtering.

## Full transition enumeration

The same driver also checks `paxos_expand` in the `X64Expand` and `Arm64Expand`
directories. This function takes a [model descriptor](Expand.h), selects
labels, enumerates values, quorums and selected acceptor sets in nested
loops, and writes the successor changes from all four actions. The domain
lists are independent inputs. There is no precomputed Cartesian product,
enabled-action list or table of transitions. Each label node stores its
kind and a ballot or pointer to the current acceptor slot.

[Expand.lean](Expand.lean) proves that decoding these rows, including
the action labels read directly from the rows, gives exactly the ordered
transitions of the original Veil model. [ExpandMemory.lean](ExpandMemory.lean)
describes the read-only input and disjoint output storage. [The linked theorem](ExpandLink.lean.in) proves one ABI call of the entire
combined image using the [four nested loops](Iterate.lean.in), [entry](Enter.lean.in)
and [return](Exit.lean.in). Given a descriptor for the current snapshot,
readable parameters, 48 bytes of stack and disjoint output storage, the
binary returns the end of the exact change list and preserves all unused
output slots. The capacity bound in [Batch.lean](Batch.lean) reserves one
row per prepare, one per triple of Phase 2a choices, and one per input
message for each promise and vote label. [ExpandTest.c](ExpandTest.c) compares the
executable against an independent implementation of the original ballot
condition for 8,192 randomized expansion requests and eight directed
cases, including an acceptor beyond the first 64 positions.

## Snapshot construction and TypeOK

The same driver links and verifies `paxos_maps` in the `X64State` and
`Arm64State` directories. [MapsLink.lean.in](MapsLink.lean.in) proves that a
zero-tag operation initializes the three maps of the exact initial state.
For every typed change, the binary constructs the three maps of the
corresponding successor from the unchanged parent. The returned word is
one exactly when the output satisfies the model's `TypeOK` invariant.
[MapsModel.lean](MapsModel.lean) proves that every row emitted by
`paxos_expand` is typed and that the initial message list is empty.
[MapsTest.c](MapsTest.c) exercises 3,901 cases including empty inputs
and a deliberately invalid ballot map.

The paired `paxos_insert` call writes the other part of the successor,
its ordered message array. The implementation uses one scan and preserves
the order of constructors and fields in the original `OrdList` instance.
An existing message is never inserted twice. [InsertLink.lean.in](InsertLink.lean.in)
proves that the contents, length and end pointer agree with the corresponding
Veil state. [InsertModel.lean](InsertModel.lean) supplies a verified,
order-preserving codec for arbitrary nonempty finite domains up to the
signed comparison bounds. [InsertTest.c](InsertTest.c) compares against
4,096 independent insertions. It also checks the unfilled tail.

## Consistency

`paxos_consistent` consumes the message array and the same quorum nodes
used during expansion. It uses both fields of each member entry. It scans
votes, tests each quorum for a matching vote from every member and rejects
two different chosen values. A successful quorum must contain a vote by
the original model's `quorum_intersection` assumption. Thus candidate
ballots and values can come directly from the vote rows, even in arbitrary
states. The ABI represents `none` by zero.

[ConsistentLink.lean.in](ConsistentLink.lean.in) proves equivalence to
`Paxos.Consistency` for the bytes of the linked function, including both
nested scans. [ConsistentTest.c](ConsistentTest.c) independently quantifies
over all values and ballots on 4,096 random inputs, including 2,424
conflicting states.

## Individual assembly routines

| Function | Inputs | Result |
| --- | --- | --- |
| `paxos_request` | Raw messages, tag, ballot, value and one output slot | Emits a prepare or proposal on a fresh positive ballot. It scans for an existing request with the same tag and ballot, regardless of value. |
| `paxos_responses` | Raw messages, one acceptor's key and three map entries, phase and one spare slot per input message | Emits every enabled promise or every enabled vote for that acceptor. |
| `paxos_allowed` | Raw messages, candidate ballot and value, and one triple per acceptor giving its key, selection bit and quorum bit | Returns whether the selected replies cover the quorum and allow this value. The nested loops compute the highest prior ballot overall and the highest one matching the candidate. |

The first two functions return a pointer just past the rows written and
preserve untouched slots. One call implements the complete 1a, 1b or 2b
action for a fixed label. Phase 2a uses both the eligibility test and request
function for the candidate combinations.

## Scope of the proofs

For the individual routines, [Quorum.lean](Quorum.lean) enumerates action labels and the outer Phase 2a
choices of value, quorum and selected acceptor set. [PaxosRows.lean](PaxosRows.lean)
describes the encoding of input arrays and decoding of successors. These
operations are represented by Lean functions in the proof. The C tests invoke
the individual functions directly. The full executable uses the fused
expansion routine described above.

A message or successor row occupies five 64-bit words giving its tag, ballot,
acceptor key, prior ballot and optional value key. Tags 1, 2, 3 and 4 stand for
1a, 2a, 1b and 2b respectively. Unused fields are zero. Input messages follow
the model's enumeration order. The `Codec` must round-trip acceptors and
optional values, including the distinction between no value and a value.

Each output row represents a change relative to the **same unchanged parent**.
Decoding inserts the row's message. A promise additionally writes the maximum
ballot. A vote writes the maximum ballot, vote ballot and value. For example,
two enabled votes produce two distinct successor records. The second vote
does not build on the first successor.

## Proof statements and bounds

[Linked.lean.in](Linked.lean.in) contains `linked_prepare`, `linked_responders`
and `linked_proposals`. They connect the linked symbols to the exact ordered
lists of the extracted actions, including multiplicity. For Phase 2a the
theorem specifies both ABI calls and composes their results with the Lean
enumeration. [Quorum.lean](Quorum.lean) proves `actions_eq` and `transitions_eq`
for the row specifications used by these calls. The latter is an equality
with `Paxos.enumerableTransitionSystem` at the Lean level.

- Ballot comparisons require `maxBallot + 2 ≤ 2^63`.
- Counts must fit in a word. The proposal scan also requires the message
  array's byte length to be less than `2^64`. Calls require the stated
  readable inputs, writable output slots and ABI frame.
- The model abstracts message sets through `TSet`, whose interface supplies
  no law for `filter`. The Phase 2a proof uses `FiltersInOrder`. The lemma
  `ordList_filter` discharges it by definition for the example's `OrdList`
  instance at arbitrary parameter sizes.

For the linked Lace proof, fewer than `2^37` states may be reachable
and [`rowBound`](Instance.lean) must be below `2^24`. Reserve at least one
key slot beyond the reachable state count. The arena must fit each distinct
snapshot once, plus scratch space for one candidate. A state with `m`
messages and `a` acceptors occupies `32 + 32*a + 40*m` bytes in the arena.
The sufficient scratch bound is `8*(4*a + 5*messageBound + 9)` bytes.
A caller can choose smaller capacities to detect exhaustion, but the
success theorem requires sufficient capacity.
