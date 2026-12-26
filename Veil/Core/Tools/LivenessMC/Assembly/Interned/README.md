# Lasso in assembly

Start with [`Complete.binary_veil`](Outer/Binary.lean.in). Given a finite
reachable system, a property, and a model implementation meeting the
[machine interface](Outer/README.md), execution reaches the caller's
exit PC. Decoding the machine state gives the **same answer as
`checkFairInterned sys p`**. This includes the count for an empty search
and the ordered stem and loop for a counterexample. The theorem also gives
[`Native.Correct`](Native/Fair.lean.in) for the returned answer. This
states that every run satisfies the property, or that a violating run
follows the returned lasso at every index.

## Run a Veil model

Use [`#temporal_check assembly {}`](../../../../../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
after `#gen_spec`. The [emitter](Compiled/emit.py) uses the linked proof
driver's assembly generator for both targets. The host compiler selects
the x86-64 or ARM64 image. [Veil](../Rows.lean) supplies the initial
states, fairness descriptors and ordered successors as the checker asks
for them. It interns states and decodes the final IDs. The [adapter](Compiled/Bridge.c)
manages storage and invokes the assembly routines for branch dispatch,
search, fairness rechecks and witness construction. This default run
trusts the compiled Lean and C code. The proof below describes the
obligations of an independently verified model implementation.

## Check the entire linked program

From the repository root with the [Kraken dependencies](../../../Assembly/README.md),
Clang and LLD installed, run the following command on Linux. For both
architectures on x86-64, put `qemu-aarch64` on PATH and point `SYSROOT`
at the AArch64 Linux sysroot. Omit the option for the native CPU alone.

```sh
python3 -B Veil/Core/Tools/LivenessMC/Assembly/Interned/Linked/check.py \
  --arm-sysroot "$SYSROOT"
```

In the printed build directory, inspect `X64/` or `Arm64/`. The checker
symbol `lasso_single` in `test` corresponds to `combined.s` and
`SingleImage.lean`. The top theorem is in `OuterBinary.lean`. The build
checks the encodings at the linked addresses, lifts the component proofs
to the same executable, and audits the theorem's axioms. The ELF reader,
ISA encoders and Kraken semantics are part of the trust boundary.
The C test harness exercises components of the checker separately.

| What to inspect | Instructions and proof |
| --- | --- |
| Formula determines which search to use | [Entry contract and both routes](Outer/Complete.lean.in) |
| Seed the interner with all initial states | [Initial calls and target insertion](Native/Seed.lean.in) |
| Interned Streett DFS and fairness rechecks | [Pass](Pass.txt), [queue controller](Prune/Drive.txt), [search theorem](Prune/Binary.lean.in) |
| Latched Dijkstra DFS for feasibility and product searches | [Controller](Cross/Driver.txt), [reference trace](Cross/Trace.lean), [machine execution](Cross/Verified.lean.in) |
| Stem recovery, cycle construction and validation | [Path routines](Path/README.md), [handoff](Native/Bridge.lean.in) |
| Disjunct order and counters | [Pruning](Native/Branches.lean.in), [crossing](Outer/CrossRun.lean.in) |
| Returned registers, state IDs, frames and witness buffers | [Pruning](Native/Decode.lean.in), [crossing](Outer/CrossRead.lean.in) |

The model supplies initial data, translated property descriptors,
on-demand expansion and ABI transfers. The hypotheses constrain these
transfers using Kraken steps in the combined program. A new model must
prove these obligations for its own code and allocate sufficient storage.
The checker theorem binds the checker bytes. It does not certify the C
test harness or any separately supplied model binary.

## Inspect just the Streett pass

The [whole-pass theorem](Loop/Verified.lean.in) covers the depth-first
Streett pass in `Lasso.InternNat.streettRunM` on both architectures.

To check the host architecture, run

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Interned/check.py
```

On an x86-64 host with QEMU user mode on PATH and an AArch64 Linux sysroot
containing the C headers, static libraries and GCC runtime under `usr/`, run

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Interned/check.py --arm-sysroot "$SYSROOT"
```

The command prints the build directory under `.lake/veil-assembly/`. Look in
`X64/` or `Arm64/` for the executable `test`, the assembly `kernels.s`, and the
quotation `PassImage.lean`. The driver quotes the assembly source in Kraken
syntax and extracts the address and bytes from the linked executable.
Lean checks that the instruction encoding at that address agrees with
those bytes. The linked theorems for an architecture refer to the
same image, including the controller and seven helpers. The driver elaborates
the generated Lean files and checks dependencies with `collectAxioms`, allowing
only `propext`, `Classical.choice` and `Quot.sound`. It also changes one byte
in each of the eight symbols in separate copies of the executable and
checks that the ELF binding rejects every copy. As with the other assembly
experiments, extraction from ELF and the instruction encoders are trusted.

## What runs

[Pass.txt](Pass.txt) is the controller. [pass_asm.py](pass_asm.py) emits
the instructions for each CPU. [Pass.h](Pass.h) defines the call ABI.
A caller provides a root sequence, status cells, storage for live vertices
and DFS frames, edge and label buffers and compiled acceptance masks.
There is no model-specific graph or state count in the checker.

| Return | Meaning | Caller action |
| --- | --- | --- |
| 0, EMPTY | The roots are exhausted | Process the pending work accumulated during the pass |
| 1, EXPAND | A fresh vertex was pushed | Set the frame size, check capacity, supply the row if it fits and resume |
| 2, PENDING | A closed component needs another fairness check | Consume the selected options and the live slice before resuming |
| 3, FOUND | The pass found a witness component | Read the anchor, stem, selected options and retained successor rows |
| 4, FULL | A frame, live slot or edge buffer has no room | Report a resource failure |

On EXPAND, set `top->size` to the successor count. Check that the count
fits in `capacity` before writing either array. If it fits, write the
ordered successors with their option bits to `edges` and their acceptance
masks to `marks`. Otherwise leave both arrays untouched and resume with
just the count to obtain FULL. After FULL, `top` can equal `framesEnd`.
Do not dereference it.

The property code scans retained edges internal to the component. It
intersects the surviving regions, accumulates seen marks, checks conjuncts
in order and returns an option mask. The caller supplies the labels on
each edge. The current representation requires fewer than 64 acceptance
marks, at most 64 option and option-mark bits combined, representable
counts and disjoint buffers as specified in the theorems. The capacity
comparison requires the row size and capacity to be below 2⁶³. For 16-byte
edges, dispatch and scan require the relevant edge count to be below 2⁶⁰.
The root count must be below 2⁶¹ and the live slots must occupy fewer
than 2⁶⁴ bytes at flush. The interning
routine is available separately. The test driver supplies vertex identities
directly.

## Reading the proofs

Start at [linked_streettRunM](Loop/Verified.lean.in). Given a finite arena,
a compiled property, an ordered root list and a model expansion function,
Lean produces one answer. The theorem proves both the reference equality

```lean
streettRunM c.cs c.committed expand roots m = some answer
```

and [Execution](Loop/Session.lean.in) of the linked machine code with that
answer. The proof starts with an empty DFS and live stack, zero status
words and arbitrary unused buffer contents. At EXPAND the caller receives
a fresh key, a size word and writable buffers. It supplies the ordered
expansion of that key and may change its own model memory. At PENDING
the caller receives the option mask and the live component before
retirement. It may update its queue with the exact pending array that Lean
would produce. Both callbacks resume via the public ABI. EMPTY and FOUND
return the same exploration count as Lean. FOUND also returns the anchor,
stem, selected options and ordered successor rows.

The theorem quantifies over every valid callback reply. The
[composition theorem](Loop/Compose.lean.in) reduces the full program's
Kraken execution proof to two handler obligations. A handler starts at
the actual return PC and runs to the next ABI entry. The combined
program must contain the same pass at the same address.

An EMPTY return [restores the arena](Loop/PassReuse.lean), including
the caller's whole root array, status words, stack and buffer cursors.
The [next candidate](Loop/PassCandidate.lean) can reuse this storage
with a smaller domain, new roots and new committed options. The counter
starts at `prior` and adds the discoveries in this pass. Its sum with
the size of the domain must fit in one word.

The [arena](Loop/PassArena.lean) reserves one spare frame and live slot
beyond the maximum domain size, with enough edge storage for the degree
bound at every slot. Those capacities rule out FULL during the proved pass.
The independent capacity lemmas below also cover smaller buffers.

| Code path | Main lemmas and source |
| --- | --- |
| Multiple roots, including repeated or exhausted roots | [linked_begin](Boundary/Begin.lean.in) and [the unread suffix](Boundary/RootList.lean) |
| Row retention, capacity failure and pending resumption | [linked_expand and linked_pending](Boundary/Resume.lean.in) |
| Reuse of released storage for the next root | [linked_restart](Boundary/Restart.lean.in) |
| Ordered dispatch and its reference continuation | [linked_routes](Dispatch/Run.lean.in) and [dfs_resume](Dispatch/Dispatch.lean) |
| Fresh child and the first child after expansion | [linked_child](Boundary/Child.lean.in) and [linked_expand_child](Boundary/Expand.lean.in) |
| Dead and live targets, including repeated edges | [linked_seen](Dispatch/Seen.lean.in) |
| Non-root return and restoration of the parent cursor | [linked_parent](Boundary/Parent.lean.in) |
| Incomplete and full acceptance masks, candidate and witness exits | [linked_discard and linked_finish](Flush/Finish.lean.in) and [linked_packed_finish](Boundary/Packed.lean.in) |
| Witness vertices, successor rows and selected options at the ABI return | [Witness.readback](Boundary/Witness.lean) |
| Stem read from the DFS frame chain | [Witness.stem](Boundary/Stem.lean) |
| Agreement of early row storage with Lean's deferred writes | [Recorded.pop, push and update](Recorded.lean) |
| Status lookups, ancestor ordering and validity of retained rows | [Recorded.component](RecordedInv.lean) |
| Termination and expansion counts of the reference algorithm | [Pass.lean](Pass.lean) and [Counts.lean](Counts.lean) |

[The induction](Loop/Induction.lean.in) uses the number of undiscovered
vertices and the work left in open frames. A fresh vertex decreases
the first count. An edge to a known vertex or a pop decreases the second.
[The invariant](Loop/PassInvariant.lean) records only the rows already
observed. [Release](Loop/PassRelease.lean) recovers the unused stack
and buffer suffixes on retirement, even if the next root immediately
overwrites the freed storage.

The component proof uses a well-formed compiled property, a closed graph,
Lasso's `InvF` invariant and the packed edge labels. For a FOUND return,
`linked_packed_finish` establishes that the live slots contain the witness
vertices and row lengths. Reading the contiguous edge buffer using those
lengths recovers the exact ordered targets. The proof uses the saved
buffer base, so it works independently of the per-vertex edge pointers.
The stem proof walks from the current frame to the root through the
live-slot link at byte 48 of each frame. It identifies the same vertex
sequence as Lean, in reverse order. [The closing-frame proof](Loop/PassClosing.lean)
extracts every ancestor link from the memory invariant.

[The recheck theorem](Prune/Candidate.lean.in) specializes the linked
pass to `candidateRunM`. It reuses the same arena, roots the pass at the
saved component, restricts all successor rows to its members, and starts
from the cumulative count. [Row legality](Prune/CandidatePass.lean)
follows from the original row bounds even when edges leave the component.
The expansion callback receives a proof of sufficient space for one
maximum-degree row. The pending callback receives the component's domain
and the fact that its live slice has distinct keys.

The [linked search theorem](Prune/Binary.lean.in) discharges scheduling
and filtering inside `lasso_drive`. The caller supplies raw model rows.
The [driver guide](Prune/README.md) gives the build command, required
workspace, and precise relation to `pruneLoopM`. The endpoint of this
theorem is the accepting component or exhaustion. See [witness reconstruction](Path/README.md)
for the later steps of `Lasso.InternNat.checkFair`. The [timing harness](../../../../../../Benchmarks/GenericLasso/README.md)
measures the current search through component discovery or exhaustion.

[Oracle.lean](Oracle.lean) and [Test.c](Test.c) compare 1,024 on-demand
searches by default. Pass `--trials 32768` for the larger suite. They compare
the expansion order, candidate sequence, explored count, dead set and
returned witness data with the shipped Lean pass. The two sequences are
compared separately. The tests encode candidate sets and witness options
as bit masks and supply synthetic edge labels. They do not test compilation
of a Veil property. The C harness
also checks a 100,000-vertex chain, a cycle back to the midpoint and a
failure on the final push. These tests are separate from the Kraken proofs.
