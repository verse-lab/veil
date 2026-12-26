# Native Raft checker and verified successor routines

These experiments cover all ten action labels in [Examples/TLA/Raft.lean](../../../Examples/TLA/Raft.lean) on x86-64 and AArch64. The eight action routines prove equalities with `Raft.NextAct.extracted` for an arbitrary configuration and the indicated label. The code operates on the current state and action parameters without precomputed transitions.

## Running the checks

From the repository root on x86-64 or AArch64 Linux, run the native proofs and tests.

```sh
python3 -B Benchmarks/AssemblyActions/Raft/check.py
```

On x86-64, cross-check both targets using a Linux AArch64 sysroot with a GCC toolchain under `usr/`. The Arm test executables are statically linked.

```sh
python3 -B Benchmarks/AssemblyActions/Raft/check.py \
  --arm-sysroot /path/to/arm64-sysroot --qemu qemu-aarch64
```

The driver uses Veil's Lake environment, Lean, the shared Kraken build, Clang and LLD. Each run prints a fresh directory under `.lake/veil-assembly/`. For each architecture it links the assembly FIFO, slot dispatcher, thirteen Raft kernels, snapshot interner, and a C driver. Sizes 1, 3, 7, 127 and 1,021 exercise the individual kernels. The driver extracts the bytes of each entry point from that ELF. For each of the thirteen kernels and the shared interner, Lean verifies the encoding of the Kraken quotation against those bytes and proves the ABI and memory effects. The driver rejects proofs that use axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The C driver allocates buffers, initializes the runtime, invokes the assembly and reports the result.

## Running the native checker

The executable takes the number of servers, `MaxClientRequests`, state capacity, arena size in MiB and per-parent scratch size in MiB. For example, from the printed build directory run

```sh
X64/raft 1 3 3000 16 1
X64/raft 2 1 3300000 6000 4
```

[The model provider](Raft.model) reads the parent payload, builds temporary views, advances one cursor through the labels, calls the kernels, and gathers each successor directly into the interner's candidate buffer. [The generator](native.py) emits this code as assembly for each architecture. There is no runtime Python, C or Lean callback. Only views of the current parent are reused. The provider reports exhaustion if the allocated storage or the FIFO's 24-bit successful transition index runs out. The driver accepts positive server counts and capacities below 2³⁷ and request limits below 2⁶³. As in the original, the request counter starts at one.

A sixth argument is for differential testing only. It limits expansions and prints every discovered payload in order. The [Lean test](Reference.lean) independently runs the original enumerable transition system and serializes the states after discovery. The tests compare these words for complete one-server runs with request limits 1, 2 and 3, the first 2,200 expansions with two servers and 90 with three. They also check independent exhaustion of the arena, interner and scratch storage.

## Theorems and representations

[`RaftInitialize.<ISA>.linked_init`](InitializeLink.lean.in) proves that the initializer overwrites its output with a 64-byte header and a 64-byte row for each server. The [decoded snapshot](InitializeModel.lean) gives exactly the original list of initial states for every old backing store. The header records the history bit, request count, decrease bit and empty references to the remaining collections.

[`RaftActions.<ISA>.linked_transitions`](ActionsLink.lean.in) connects all ten actions to their linked entry points. It proves equality with the full raw transition list of `Raft.enumerableTransitionSystem`, preserving order, duplicate outcomes and assertion failures. The [dispatcher](Actions.lean) uses decoded machine results for every label.

[`RaftValidate.<ISA>.linked_validate`](ValidateLink.lean.in) checks the original state constraint and both invariants by reading [the normalized snapshot](StateRead.lean) directly. It loads the decrease bit from the header and visits each server row once. The [scan](Validate.lean) keeps one flag for each term allowed by `TermBound`. The return value is 2 for an excluded state, 0 for an accepted state, and 1 for a violation. Exclusion takes priority even when a violation has already been found.

[The full-image proof generator](full_image.py) also checks the entire linked `lace` function, including the FIFO, model controller, interner and all thirteen Raft kernels. Its generated theorem `LaceImage.encoded` is the original Kraken program encoding equality. To bound proof memory use, [the ARM64 proof](ImageArm64.lean) and [the x86-64 proof](ImageX64.lean) check 128-directive segments with absolute positions against the global labels and prove concatenation preserves the encoding. [The width and label certificates](ImageWidths.lean) provide a linear width check and reject any label-number collision.

[The suffix lemmas](ImageSuffix.lean.in) prove that each standalone `CallSpec` also holds in the complete machine executable with the same registers, stack, heap and return address. The generated `LinkedImage.lean` checks all fourteen symbols. The shared [snapshot wrapper](../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Snapshots/DispatchLink.lean.in) proves the transfer from the FIFO to `model_next` and the return paths for success, failure and exhaustion of the current successor list. Its `LaceImage.connected` theorem checks the actual interner alias in this executable.

[`RaftActions.<ISA>.full_transitions`](Execution.lean.in) restates the action theorem with every call using the step relation of the *whole* linked executable. The [driver](check.py) derives `FullReturns` from each kernel's existing ABI specification, then applies its embedding proof to the original action equality. The caller still supplies the documented heap views and interprets each resulting delta. This is the boundary between the axiom-checked calls and the remaining controller proof.

Replace `<ISA>` by `X64` or `Arm64`. The theorem templates are linked below. The outputs are raw outcomes, including the term-3 candidate produced by a timeout from term 2 before Veil applies `TermBound`.

| Linked theorem | Raft actions | Machine output |
| --- | --- | --- |
| [`RaftRows.<ISA>.linked_local`](RowsLink.lean.in) | `Restart i`, `Timeout i` | Updated 64-byte server row, history bit and enabled flag |
| [`RaftPackets.<ISA>.linked_packets`](PacketsLink.lean.in) | `DropMessage`, `DuplicateMessage` | All enabled key and multiplicity pairs in Veil order, plus the end pointer |
| [`RaftAppend.<ISA>.linked_append`](AppendLink.lean.in) | `ClientRequest i` | Updated log buffer and next client request number |
| [`RaftElection.<ISA>.linked_elect`](ElectLink.lean.in) | `BecomeLeader i` | New role and both initial replication indices after the quorum test |
| [`RaftVote.<ISA>.linked_vote`](VoteLink.lean.in) | `RequestVote i j` | Complete vote-request key and new message count |
| [`RaftReplicate.<ISA>.linked_replicate`](ReplicateLink.lean.in) | `AppendEntries i j` | Compact message key and multiplicity, disabled result or assertion failure 4 |
| [`RaftCommit.<ISA>.linked_commit`](CommitLink.lean.in) | `AdvanceCommitIndex i` | New commit index, decrease flag, disabled result or assertion failure 10 |
| [`RaftReceive.<ISA>.linked_receive`](ReceiveLink.lean.in) | `Receive` | One of fourteen update codes per packet and the computed replication index where applicable |

The assembly uses action-specific views of one immutable backing snapshot.

* Server rows use copy-on-write references. A reset replication reference denotes next index 1 and match index 0 for every peer. The history flag includes all logs from the source snapshot.
* Each packet output describes a separate successor using an immutable key vector. Dropping the last copy leaves a zero-valued entry in the map.
* A client append takes a contiguous private log with one spare slot. A successful election replaces a pair of vote and log counts with the new replication indices shared by all peers.
* Both senders use the same assembly dictionary scan. The index stores active message keys from the current bag and is independent of the destination query. A vote header holds the sender's ID, term and log metadata. A replication key refers to the current source log by server ID and previous index. That index identifies the previous term and a slice of at most one entry. The code handles next index zero, clips the commit index and reports the original assertion if the previous index exceeds the log length.
* The commit routine accepts the log, the previous committed log, and match indices for the other members of the server set. It scans from the end of the log, counts the leader once, stops at the highest index with a quorum and then checks its term. Index 1 commits an empty log as in the source specification. The routine compares every entry of the previously committed prefix, including the values. Its third argument points just past the leader’s log. The second argument is unused.
* A single [Receive](ReceiveBatch.lean) call walks the message bag in order and writes one pair of words per message. Each input descriptor contains three pointers to the message and count, raw recipient fields and current log. These read-only views may alias. The [decision tree](Receive.lean) loads terms from up to two dynamically selected log entries. It handles all four RPCs, including messages from older and newer terms. The [generator](receive.py) emits the assembly and a proof script for the selected ISA. The [decoder](ReceiveDecode.lean) applies the resulting changes in bag order and skips disabled steps and zero-count keys.

## Snapshot equality

[`RaftWords.key_eq`](StateModel.lean) proves that the stored sequence of words is equal exactly when the two complete Veil states are equal. It includes all message fields and counts, including keys with zero multiplicity, replication indices, election records, logs and voter history. Ordered maps and sets use their canonical traversal. No absolute address enters the sequence.

The [encoding](StateWords.lean) places the header and server fields before the variable-length payload. Empty collections contribute no payload. Reset peer indices and an entirely empty log array are represented by zero tags. Each ordinary natural occupies a single word. The maximum word is an escape for larger values so equality remains exact even for values outside the machine routines' supported ranges.

[`RaftWords.<ISA>.linked_initial_key`](StateLink.lean.in) proves that `raft_init` builds exactly the [interner's candidate payload](../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Snapshots/Intern.h) given a buffer with the right byte length. The [lookup proofs](StateStorage.lean) relate the interner's payload comparison to Raft state equality. [`RaftWords.<ISA>.linked_intern`](InternedLink.lean.in) proves that the linked machine routine returns the ID specified by [looking up the full Veil state](StateIntern.lean) and updates both the hash table and reverse index accordingly. The C test calls `lace_intern` on independently initialized candidates and a changed candidate in one hash bucket to exercise collisions.

## Enumerating labels

[`RaftCursor.<ISA>.linked_cursor`](CursorLink.lean.in) proves that the sequence of calls to the cursor routine visits each parameterized label in the order of the original `Enumeration.allValues`. Both two-argument labels vary the rightmost server fastest and include same-peer attempts. [The proof](CursorModel.lean) covers arbitrary nonempty domains below 2⁶¹, including the handoff to `Receive`, `DuplicateMessage` and `DropMessage`. The two return registers hold the packed next phase and outer index, and the next inner index. The test visits 2,089,987 parameterized labels at 1,021 servers on each architecture.

## Materializing changes

[`raft_gather`](Gather.lean) copies ordered slices into a fresh snapshot and writes its exact length. Slices can refer to overlapping read-only data, so unchanged spans can point directly at the old snapshot. The link and key slots belong to the interner.

The [linked local and packet proofs](GatherLink.lean.in) connect the outputs of `raft_local` and `raft_packets` to this builder. With the [specified slice descriptors](GatherModel.lean), its output is exactly the canonical key of the decoded successor. [The history routine](History.lean) searches a sorted vector of log slices for each server log. It returns an insert flag and the number of entries following the insertion point, including an equal entry if present. Entry fields are below 2⁶³ and lengths fit in machine words. [The proof](HistoryLink.lean.in) shows that the decoded sequence of linked calls gives the exact `allLogs` union from the source model, including repeated and empty logs. The machine implementation of the outer fold and the splice still needs a proof.

The [integration test](Test.c) exercises initialization, both local actions, gathering, validation and interning. It checks every server from the initial state, where the history union adds just the empty log.

## Scope and bounds

All calls require valid disjoint memory as specified by Kraken. The source state satisfies Raft's own `TermBound` except for the packet enumerator, receiver and property scan, which need no term bound. The server count, theory parameters and state are runtime inputs. The following limits are representation bounds.

| Routine | Bounds |
| --- | --- |
| `raft_local` | A valid server index into the supplied table |
| `raft_packets` | Packet counts and input length fit 64 bits. Provide at least one output slot per input entry |
| `raft_append` | Both words of each log entry fit 64 bits. Client counter and request limit are below 2^63 |
| `raft_elect` | Server count below 2^63 and next index fitting 64 bits |
| `raft_vote` | Server count, log length, last term and active dictionary size fit 64 bits |
| `raft_replicate` | Server count and active dictionary size fit 64 bits. Log length, commit index and next index are below 2^63 |
| `raft_commit` | Both words of every log entry fit 64 bits. Match indices, log lengths, commit index, server count and twice the number of peers plus two are below 2^63 |
| `raft_receive` | The packet count fits 64 bits. Provide one output slot per input descriptor. Each [message or recipient field](Receive.lean), including the accessed log terms, is below 2^63 |
| `raft_validate` | The server count fits 64 bits. The [compact layout](StateRead.lean) uses one word per header or row field. The request counter and all current terms must be below 2^64 − 1. Escapes in the variable-length payload are permitted |
| `raft_init` | Server count plus one fits 64 bits. Provide one header block and one block per server |
| `raft_gather` | The number of slices and the total payload byte length fit 64 bits. Provide writable payload space and a length word |
| `raft_cursor` | Positive server count below 2^61, phase below 7 and both cursors below the server count |
| `raft_history` | Each term and value is below 2^63. Lengths and counts fit 64 bits |

The [controller language](Controller.lean) models 64-bit expressions on owned memory. Its [expression proof](ControllerExpr.lean.in) shows that the specified instruction sequence at any point in a Kraken program computes the requested value, preserves earlier arguments and the context pointer, and leaves memory untouched. The [store proofs](ControllerStore.lean.in) cover assignments to local slots and dynamically indexed addresses. These lemmas use the same processor semantics as the kernels, including every choice of unspecified x86 status flags.

The [controller renderer](script.py) records a 793-command [word program](ControllerFlow.lean) during assembly generation. The proof checks the register bound and [lowers the commands](ControllerLower.lean.in) back to instructions in Lean. The generated theorem `provider_image` checks this entire sequence against the actual linked program, beginning at `model_next`. The [branch proofs](ControllerBranch.lean.in) include both outcomes of comparisons and resolve destinations using the executable's unique labels. [Argument evaluation](ControllerParams.lean.in) preserves earlier register values. Proving the behavior of the composite copy, allocation, slice and call commands remains open.

The [native dispatcher](Raft.model) has differential tests. Proving that it constructs the required kernel inputs, applies their outputs to the right fields, and returns all and only the specified candidates to the FIFO is still open. The action equalities do not establish an end-to-end binary checker or a speedup. The [parent experiment](../README.md) checks smaller arithmetic and guard routines separately.
