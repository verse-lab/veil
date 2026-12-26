# The Lasso fairness queue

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
The caller supplies the saved sets and runs the restricted search. These
theorems cover the scheduling operations independently of that caller.

Run from the repository root with the [assembly dependencies](../../../../Assembly/README.md).
On an x86-64 Linux host with QEMU and a Linux AArch64 sysroot, run

```sh
python3 -B Veil/Core/Tools/LivenessMC/Assembly/Interned/Prune/check.py --arm-sysroot "$SYSROOT"
```

Omit the sysroot to check just the host. The test binary exercises nested
insertions, empty and exhausted batches, high bits and already committed
options. Both scheduling functions are quoted together from the same ELF.
