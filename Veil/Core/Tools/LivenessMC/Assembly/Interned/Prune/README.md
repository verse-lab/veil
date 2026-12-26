# The Lasso fairness queue

[Drive.txt](Drive.txt) describes the outer assembly loop. The shared
[emitter](../pass_asm.py) produces the x86-64 or ARM64 instructions. Use
[lasso_drive](Drive.h) to search until an expansion is needed, an accepting
component is found, the queue is exhausted or storage runs out. Each
expansion needs an array of target pointers, region bits and marks from
the model. The driver filters the array, sets the size in the top frame,
and resumes the DFS. PENDING and a completed pass with more work are
internal events. A fresh call returns FULL if the next saved component,
batch or input row would exceed the supplied workspace.

The [layout proof](Embedded.lean.in) places the DFS and queue images inside
the linked search executable. The individual routine proofs lift through
that layout. [Width.lean.in](Width.lean.in) verifies the controller's loop
that computes the bucket count for capture. [Receive.lean.in](Receive.lean.in)
verifies the instructions from `drive_supply` through the jump to
`drive_resume`. [Resume.lean.in](Resume.lean.in) proves that the call at
that address enters the linked DFS with its required stack and arguments.
It also verifies the branches on the returned status. [Caller.lean.in](Caller.lean.in)
splits the controller’s 64 bytes of stack between its own saves and
the nested DFS call. The [x86-64](X64/Shell.lean.in) and [ARM64](Arm64/Shell.lean.in)
proofs check the prologue, phase dispatch, and epilogue at the linked addresses.
[Launch.lean.in](Launch.lean.in) proves that a fresh call initializes the queue
tail, an expansion reply delivers the filtered row, and both reach the linked
DFS entry. The nested return restores the controller before status dispatch.
[binary_search](Binary.lean.in) is the combined theorem. Given a valid
arena, an ABI call and a verified model row provider, the linked
program reaches a result satisfying [Outer.Search](../Outer/OuterSearch.lean).
The three cases are a first-pass witness, exhaustion and a recheck
witness. Their equations use `streettRunM` and `pruneLoopM` directly.
[observed](Search.lean.in) describes the returned registers, counters
and witness cells. Run both architectures with

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Interned/Prune/check.py \
  --with-pass --trials 4096 --arm-sysroot "$SYSROOT"
```

[Initial.Ready](Initial.lean.in) gives a sufficient workspace bound
before any row requests. For N possible vertices, reserve N times the
product of (1 + number of options) over fairness conjuncts, for each
of the saved root and batch buffers. This is conservative. The proof
[charges each captured component](Pending/PassBudget.lean) to vertices
retired by that pass. Committing a conjunct removes its factor from
the bound for descendants. [linked_rechecks](Recheck.lean.in) also
accepts the smaller [Fits](Capacity.lean) bound. All sizes and counters
must fit the indicated machine words. Running out of space is a
resource error and cannot be treated as an empty search.

The [assembly](X64/Prune.s) and [ARM64 version](Arm64/Prune.s) implement
candidate scheduling for the interned Streett search. Start each pass with
`tail = &head`. When the pass reports PENDING, save the component, then call
`tail = lasso_offer(tail, fresh, committed, selection)`. At EMPTY,
`lasso_next(&head)` returns the next component and committed mask. A null
component means the queue is empty.

Each component has one node regardless of how many options are pending.
The cursor points at the link between the current pass's discoveries and
older work. Insertion there preserves discovery order while giving nested
work priority. Removing the lowest set bit enumerates options in increasing
order. A popped node's component storage must remain readable for the
candidate search, even if it has no more queued siblings.

[Linked.lean.in](Linked.lean.in) proves both ABI calls on the linked bytes.
Insertion agrees with the pending array produced by [Close.resume](../Close.lean).
Removal exposes exactly the head candidate and the remaining work from
`Lasso.InternNat.pruneLoopM`. The queue owns the link and mask fields.
The queue operations are proved independently of the routines that
construct the root arrays and run restricted searches.

Run from the repository root with the [assembly dependencies](../../../../Assembly/README.md).
On an x86-64 Linux host with QEMU and a Linux AArch64 sysroot, run

```sh
python3 -B Veil/Core/Tools/LivenessMC/Assembly/Interned/Prune/check.py --arm-sysroot "$SYSROOT"
```

Add `--with-pass` to check the DFS, restricted-pass and row delivery proofs
at their actual addresses in the same ELF. Omit the sysroot to check just the host.
The test binary exercises nested
insertions, empty and exhausted batches, high bits and already committed
options. Both scheduling functions are quoted together from the same ELF.

[Drain.lean](Drain.lean) proves that the reference `pruneLoopM` always
finishes for a well-formed compiled spec and any initial queue. The
expansion function can update an arbitrary table. Each candidate restricts
the search to its own finite state set, and every new candidate adds a
previously uncommitted option. This gives a finite trace of restricted
passes with the exact returned count, witness data and final table.

[Keep.lean.in](Keep.lean.in) proves that `lasso_filter` performs
`filterExpand` on a row supplied by the region expansion. It uses a tag at
byte 8 of each target's status record to test membership in the candidate.
The tag equals the current generation exactly for members. The returned
count and both output buffers represent the filtered successors, option
bits and marks in their original order, including duplicates. The proof
allows an empty option array. Untouched capacity remains available.

[Supply.lean](Supply.lean) connects a model row to the DFS request. On
the first pass, matching generation tags keep every target. On a
recheck, matching tags keep exactly the members of the selected candidate.
The controller requires room for the unfiltered row. It writes the
filtered row length to the requesting frame and returns unused buffer
space to the DFS. These proofs start with an encoded input row and valid
tags. The model still has to establish the correspondence of its row
with the reference expansion.

[Capture.lean.in](Capture.lean.in) proves that `lasso_capture` copies
the closing component from the live stack in the exact order of
`(sccSetOf live lo).toList`. [Order.lean](Order.lean) derives that order
from Lean’s hash table implementation, including the order of colliding
keys. For a slice of length `k` the caller provides a root buffer with
`k` slots and a zeroed bucket array with `(k * 4 / 3).nextPowerOfTwo`
slots. [BucketSize.lean](BucketSize.lean) proves that three slots per
vertex suffice for any nonempty slice. The machine proof assumes
`k < 2^58` to keep the arithmetic in range. Pass the bucket count minus
one as the mask. Each non-null
vertex record holds its scrambled hash at byte 16 and a temporary link
at byte 24. [CaptureMemory.lean](CaptureMemory.lean) proves that the
live stack and hashes are preserved and that the bucket array and links
return to zero. The routine visits each vertex twice and each bucket once.

[Restart.lean.in](Restart.lean.in) verifies that `lasso_restart` installs
the saved root interval and committed regions, clears each candidate
status, and writes the new generation tag. Given a fresh generation and
the roots in `candidate.states.toList` order, the resulting tag test
agrees with `candidate.states.contains` for every interned vertex.
The [memory proof](PruneStart.lean) preserves every other tag.

[Recheck.c](Recheck.c) also runs capture, scheduling, restart and filtering with the
DFS in one executable. [Recheck.lean](Recheck.lean) exercises the installed
`streettRunM` and `pruneLoopM` on the same deterministic graph family.
Pass `--trials 4096` to compare each expansion's vertex and committed mask,
the total number of expansions and the returned component, anchor, successor
rows and options on 4,096 searches. The entire code region from `lasso_pass` through the end of
`lasso_drive` appears in the generated `DriveImage.lean`. The C harness generates one synthetic row
at a time and supplies the hashes and buffer sizes.
These tests stop at the accepting component, before cycle reconstruction.

[Outcome.lean.in](Outcome.lean.in) follows EXPAND and FOUND through the
public return. On FOUND, the first-pass count is written only at generation
zero. The witness readback and the walk through the frames hold in the
returned memory, after this write and stack restoration. The
[dequeue proof](Dequeue/Candidate.lean.in) connects the other terminal
pass status to the next restricted search. [Raw.lean](Dequeue/Raw.lean)
checks how model rows, including missing option words, are represented.

[Model.lean.in](Model.lean.in) gives the external row contract. It
requires the caller to handle only status 1. The source slot and current
restriction at byte 136 are part of the call. The reply supplies an
unfiltered row, a new model state and the original checker memory.
The controller’s filter and the re-entry proof connect this to exactly
the DFS response in both the unrestricted and restricted passes.
[PendingLink.lean.in](Pending/PendingLink.lean.in) verifies that status 2
stays inside the search and resumes after capturing the slice.

[Round.complete](Round.lean.in) composes the controller with
`streettRunM`. Its progress invariant accounts for the complete queue
prefix, older siblings, saved roots and free storage. On exhaustion it
reaches the dequeue instructions. On success it gives the caller the
exact frame walk and component rows. The only callback is the model row
service. [Capacity.lean](Capacity.lean) describes the space spent across
successive passes.
