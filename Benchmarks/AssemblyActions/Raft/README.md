# Verified Raft successor routines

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

The driver uses Veil's Lake environment, Lean, the shared Kraken build, Clang and LLD. Each run prints a fresh directory under `.lake/veil-assembly/`. For each architecture it links all twelve Raft routines and the shared snapshot interner to a single C test harness and runs the executable at sizes 1, 3, 7, 127 and 1,021. The driver extracts the bytes of each entry point from that ELF. Lean verifies the encoding of the Kraken quotation against those bytes and proves the ABI and memory effects. The driver rejects proofs that use axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The C harness is only a test driver.

## Theorems and representations

[`RaftInitialize.<ISA>.linked_init`](InitializeLink.lean.in) proves that the initializer overwrites its output with a 64-byte header and a 64-byte row for each server. The [decoded snapshot](InitializeModel.lean) gives exactly the original list of initial states for every old backing store. The header records the history bit, request count, decrease bit and empty references to the remaining collections.

[`RaftActions.<ISA>.linked_transitions`](ActionsLink.lean.in) connects all ten actions to their linked entry points. It proves equality with the full raw transition list of `Raft.enumerableTransitionSystem`, preserving order, duplicate outcomes and assertion failures. The [dispatcher](Actions.lean) uses decoded machine results for every label.

[`RaftValidate.<ISA>.linked_validate`](ValidateLink.lean.in) checks the original state constraint and both invariants by reading [the normalized snapshot](StateRead.lean) directly. It loads the decrease bit from the header and visits each server row once. The [scan](Validate.lean) keeps one flag for each term allowed by `TermBound`. The return value is 2 for an excluded state, 0 for an accepted state, and 1 for a violation. Exclusion takes priority even when a violation has already been found.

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

## Materializing changes

[`raft_gather`](Gather.lean) copies ordered slices into a fresh snapshot and writes its exact length. Slices can refer to overlapping read-only data, so unchanged spans can point directly at the old snapshot. The link and key slots belong to the interner.

The [linked local and packet proofs](GatherLink.lean.in) connect the outputs of `raft_local` and `raft_packets` to this builder. With the [specified slice descriptors](GatherModel.lean), its output is exactly the canonical key of the decoded successor. Building descriptors still needs a machine implementation. [The history routine](History.lean) searches a sorted vector of log slices for each server log. It returns an insert flag and the number of entries following the insertion point, including an equal entry if present. Entry fields are below 2⁶³ and lengths fit in machine words. [The proof](HistoryLink.lean.in) shows that the decoded sequence of linked calls gives the exact `allLogs` union from the source model, including repeated and empty logs. The outer fold and inserting the slice at the returned position still run in Lean.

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

Snapshot encoding, materializing Veil structures from the compact results, enumerating and dispatching labels and integrating with the checker still use Lean or remain outside these machine-code proofs. The action equalities do not establish an end-to-end binary checker or a speedup. The [parent experiment](../README.md) checks smaller arithmetic and guard routines separately.
