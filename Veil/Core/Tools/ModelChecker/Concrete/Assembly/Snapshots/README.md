# Online snapshot interning

The model writes its state as a canonical sequence of 64-bit words. Its
encoding must represent equal states by equal sequences and exclude
process-local addresses and uninitialized bytes. The sequence length can
change on every edge.

The [ABI](Intern.h) takes a private table and a fresh candidate. An
existing snapshot keeps its key. A new snapshot is adopted in place and
gets the next aligned byte offset into the key array. A zero return
means that the table is full and the candidate was absent. Lookups of
existing entries still work when the table is full.

Both binaries calculate a bucket from the words at run time, scan that
bucket's linked list, compare lengths and every word for equality, then
update the index, chain and allocation cursor on insertion. No assumption
of collision freedom is needed. The payload size excludes the three
header words.

[Intern.lean](Intern.lean) describes the contents of the selected bucket
and next unused slot. [InternLink.lean.in](InternLink.lean.in) proves
the ABI effect in Kraken on the linked bytes. Disjoint frame memory
includes every other bucket, the previously assigned key slots and
the checker. [InternTableLink.lean.in](InternTableLink.lean.in) proves
that the result equals a lookup over the entire history and that the
updated table represents every bucket and the reverse index. Model
encoding, allocation and the calling search are separate obligations.

From the repository root on x86-64 Linux, run

```sh
python3 Veil/Core/Tools/ModelChecker/Concrete/Assembly/Snapshots/intern.py \
  --arm-sysroot /path/to/arm64-sysroot --qemu /path/to/qemu-aarch64
```

Omit both options to run and prove just the host architecture.
[InternTest.c](InternTest.c) compares against a full linear search on
16,384 calls per architecture, including zero storage, forced collisions,
different sizes and lookup after exhaustion.

## Connecting an assembly model

[Dispatch.h](Dispatch.h) describes the runtime passed through the
reserved marker slot zero. [dispatch.py](dispatch.py) appends the
[x86-64](DispatchX64.s) or [AArch64](DispatchArm64.s) wrapper to the
unchanged Lace loop. The model enters at `model_next` with the following
registers. Save or reload volatile arguments across calls.

| Meaning | x86-64 | ARM64 |
| --- | --- | --- |
| Context | rdi | x0 |
| Current snapshot | rsi | x1 |
| Zero-based index in the ordered row | rdx | x2 |
| Candidate storage | rcx | x3 |
| Private runtime, preserved across calls | r15 | x28 |

The model must preserve its stack pointer, the private runtime register
and the other nonvolatile registers. The stack is aligned for ABI calls.
The wrapper has saved the FIFO registers and the ARM64 return address.
The model terminates each request by jumping to one of four labels.

* `model_emit` adopts a candidate or reuses the existing key.
* `model_done` ends the row.
* `model_bad` reports a violating state.
* `model_overflow` reports insufficient space. The caller observes
  `overflow = 1` and an inconclusive return code of zero.

Check `remaining` before writing a candidate. It includes the three-word
header. The controller subtracts the actual record size on adoption.
The model never allocates or computes keys. It must not write the table,
current snapshot or saved FIFO state. [DispatchQuery.lean.in](DispatchQuery.lean.in)
proves `Query.run` from a FIFO request through lookup, execution and
optional interning to the return of a key, row end or failed invariant.
It assumes sufficient storage for a new key and the model contract
`Query.Executes`. The latter covers only the instructions between
`model_next` and the selected return label. The contract separates
the model's private workspace from the parent, saved FIFO words,
interner and unknown caller frame. The proof uses the implementation
of `lace_intern` in the same linked program. The exhaustion path still
requires a separate proof.

[Explore.lean](../Explore.lean) supplies `Blocks.runsOnline` for providers
that create keys on first discovery. At each `Cursor` the parent's key is
in the current discovery list. The private memory invariant can therefore
describe a table with exactly those keys, without allocating or populating
other states in advance. A new key extends that list once. A duplicate or
end marker preserves it. A failure moves to the terminal invariant. The
ordinary `Blocks.runsWithPrivate` theorem follows with a constant memory
invariant.

[Storage.lean](Storage.lean) describes a growing table, remaining key
slots and contiguous candidate storage. The logical catalog assigns
keys in first-discovery order. It appears only in the proof.
[DispatchOnline.lean.in](DispatchOnline.lean.in) proves `Model.search`
for both architectures. A model must establish its single-request
contract, including the private heap before and after the call, and
the correspondence between catalog keys and payloads. The theorem
then handles search, key assignment, storage consumption and duplicate
snapshots for arbitrary fuel. The storage bound reserves one spare key
slot and space for a worst-case candidate at each free slot.
