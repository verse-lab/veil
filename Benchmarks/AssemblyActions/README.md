# Paxos and Raft assembly experiments

## Generating successors

These routines take runtime parameters and read the current state on demand.
The linked Kraken proofs use the actions extracted from the original Veil
examples on both x86-64 and ARM64.

| Model | What the assembly computes | What the caller still supplies |
| --- | --- | --- |
| [Paxos](Paxos/Native/README.md) | One call of `paxos_expand` enumerates all four phases in order, including all Phase 2a combinations. A separate call initializes or updates the acceptor maps and checks `TypeOK`. | Runtime domains, label descriptors, message and acceptor arrays. |
| [Raft](Raft/README.md) | All ten labels, including the decision for each message in `Receive`. | Label selection, iteration over messages for `Receive`, and the corresponding snapshot views. |

The [Paxos expansion proof](Paxos/Native/ExpandLink.lean.in) compares the
decoded list of changes with the original ordered, labeled transitions.
The [map proofs](Paxos/Native/MapsLink.lean.in) cover the initial state with
an empty message list and the successor maps. The [Raft receive proof](Raft/ReceiveLink.lean.in)
compares the ordered list of decoded results with Veil’s `Receive` action.
One machine call handles one message.

Neither experiment yet runs the complete checker in assembly. Applying
all the changes to produce the next snapshot, evaluating every invariant
and connecting the routines to the search loop are separate proof steps.

To check the successor proofs on the host, run both commands from the
repository root. Each linked guide gives the ARM64 cross-check command.

```sh
python3 Benchmarks/AssemblyActions/Paxos/Native/check.py
python3 Benchmarks/AssemblyActions/Raft/check.py
```

## Shared word operations

The separate top-level executable tests ten word operations used by the original Veil
[Paxos](../../Examples/TLA/Paxos.lean) and [Raft](../../Examples/TLA/Raft.lean)
models. It exercises the same linked functions across input sizes. It
does no graph search and contains no precomputed state graph.

### Run

From the repository root on x86-64 or AArch64 Linux with Clang, LLD and
the [assembly proof dependencies](../../Veil/Core/Tools/Assembly/README.md),
check the host architecture with

```sh
python3 Benchmarks/AssemblyActions/check.py
```

On x86-64, also check ARM64 with a Linux AArch64 sysroot containing GCC,
its standard libraries and headers, and QEMU user mode on the path.

```sh
python3 Benchmarks/AssemblyActions/check.py --arm-sysroot "$SYSROOT"
```

The driver prints its build directory under `.lake/veil-assembly/`.
Within `X64/` or `Arm64/`, inspect `actions.s`, the linked executable
`actions`, the actual bytes and layouts in `Images.lean`, and the generated
Lean proofs. Rerun the executable with five numeric test inputs in order,
the acceptor count, value count, number of valid ballots, server count
and maximum client requests. For example, `./actions 5 7 11 5 19` runs
local checks on a native host. The test driver uses majority quorums.

### Scope of the word-operation proofs

The linked theorems bind the instruction encodings to each function in
the tested ELF. Kraken proves the return value and ABI conditions on
every legal call. The [audit](Audit.lean.in) checks the ten linked theorems
and both transition equalities. It permits only `propext`, `Classical.choice`
and `Quot.sound`.

The [x86-64](X64/) and [ARM64](Arm64/) directories contain the handwritten
prepare and timeout code and proofs. [emit.py](emit.py) emits the other
eight routines and their symbolic execution steps. Each return path must
satisfy a separate Lean specification for the word operation.

| Protocol | Linked functions and proofs | Computation left to Lean by this smaller experiment |
| --- | --- | --- |
| [Paxos](Paxos/PaxosExecution.lean) | [Prepare test, promise and vote eligibility, proposal decision, consistency and ballot checks](Paxos/PaxosLink.lean.in) | Candidate enumeration, quorum coverage, prior-vote summaries, chosen values and successor construction |
| [Raft](Raft/RaftExecution.lean) | [Timeout](Raft/TimeoutLink.lean.in), [request vote, election, client request and invariant checks](Raft/ElectionLink.lean.in), [duplicate and drop counts](Raft/NetworkLink.lean.in) | Enumeration, map and log updates, full successors, Restart, AppendEntries, AdvanceCommitIndex and Receive |

Each `transitions_correct` theorem proves exact equality with the original
ordered Lean transitions using Lean definitions of the word operations.
The linked theorems separately connect those operations to machine code.
The host caller, ELF extraction and instruction encoders are trusted.
The C harness checks local inputs. A verified model plug-in would also
need machine proofs for the remaining computations and their composition
with the search.

The Paxos proofs quantify over the model's types, quorums and ballot bound.
The prepare routine reads a caller-provided presence array and requires
`maxBallot + 2 ≤ 2^61`. Signed comparisons use operands below `2^63`.
[Raft's representation conditions](Raft/RaftExecution.lean) include a
nonempty server type, server and request counts below `2^63` and bounds
on message counts. The timeout theorem retains the model's original
`currentTerm < 3` constraint. The raw transition equality keeps the
original timeout action at terms where the constraint will discard the
successor.
