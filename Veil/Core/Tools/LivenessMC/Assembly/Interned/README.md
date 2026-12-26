# The interned Lasso pass in assembly

This directory contains an experimental port of the depth-first Streett pass in
`Lasso.InternNat.streettRunM`. It runs on x86-64 and ARM64 Linux. The combined
theorem for a whole pass is still open. Veil's default temporal checker and
`#temporal_check assembly {}` do not invoke this experiment.

## Run and inspect

Start in the repository root with the [Kraken dependencies](../../../Assembly/README.md),
Clang and LLD installed. To check the host architecture, run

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

The case proofs start from the memory and register predicates stated in
each theorem. A whole-pass proof must put these predicates together, show
that the invariant holds at every subsequent dispatch and relate successive
ABI calls to the model's expansion function. The procedure wrapper
`linked_pass` takes the body proof as an argument. The proofs of termination
and counts in Lean apply to the reference computation.

The component proof uses a well-formed compiled property, a closed graph,
Lasso's `InvF` invariant and the packed edge labels. For a FOUND return,
`linked_packed_finish` establishes that the live slots contain the witness
vertices and row lengths. Reading the contiguous edge buffer using those
lengths recovers the exact ordered targets. The proof uses the saved
buffer base, so it works independently of the per-vertex edge pointers.
The stem proof walks from the current frame to the root through the
live-slot link at byte 48 of each frame. It identifies the same vertex
sequence as Lean, in reverse order. The whole-pass proof must establish
the link invariant for every open ancestor.

A full port of `Lasso.InternNat.checkFair` also needs candidate scheduling and
rechecks, final cycle reconstruction and validation, and the other fairness
and fallback routes. A FOUND event by itself exposes the witness component.

[Oracle.lean](Oracle.lean) and [Test.c](Test.c) compare 1,024 on-demand
searches by default. Pass `--trials 32768` for the larger suite. They compare
the expansion order, candidate sequence, explored count, dead set and
returned witness data with the shipped Lean pass. The two sequences are
compared separately. The tests encode candidate sets and witness options
as bit masks and supply synthetic edge labels. They do not test compilation
of a Veil property. The C harness
also checks a 100,000-vertex chain, a cycle back to the midpoint and a
failure on the final push. These tests are separate from the Kraken proofs.
