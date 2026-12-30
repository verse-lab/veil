# Lasso witness reconstruction

Run the independent ELF proof and smoke tests from the repository root.
The native target is built by default. On Linux x86-64, pass the AArch64
sysroot to build both targets and put `qemu-aarch64` on PATH.

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Interned/Path/verify.py \
  --arm-sysroot "$SYSROOT"
```

[verify.py](verify.py) assembles the routines, links them with [Test.c](Test.c),
quotes the linked instruction bytes in Lean, checks the Kraken proofs, and
audits their axioms. The C harness exercises the calls together and remains
outside the proof. [Path.h](Path.h) defines the call arguments.

## Reading the proofs

| Task | Where to start |
| --- | --- |
| Exact BFS order, including repeated initial vertices | [bfs_correct](WitnessQueue.lean) and [linked_bfsFindPath](Search.lean.in) |
| Use a handler for on-demand row expansion | [linked_bfs_with_handlers](Compose.lean.in) |
| Recycle the search queue with fresh visit stamps | [Reusable](WitnessReuse.lean) |
| Pick the first matching edge, including marks above bit 63 | [linked_probe](Probe.lean.in) and [marked_probe](WitnessProbe.lean) |
| Recover a forward path from physical parent links | [linked_emit](Emit.lean.in) |
| Order the searches, consume marks, drop the duplicate endpoint | [linked_stitchCycleAt](Route.lean.in) |
| Run the entire cycle construction on demand | [linked_reconstruct_with_handler](BuilderComplete.lean.in) |
| Run from the wrapper entry through the final public return | [linked_begin_report](BuilderAdapter.lean.in) |
| Save and restore the caller's stack and registers | [enter and leave](BuilderABI.lean.in) |
| Read back the anchor and loop in memory | [readback](BuilderTransfer.lean.in) |
| Transfer the loop to validation in the combined ELF | [linked_handoff](BuilderHandoff.lean.in) |
| Interpret the retained component and selected options | [Snapshot.result_eq](WitnessResult.lean) |
| Check the initial state, both lengths and overlap | [linked_shape](Shape.lean.in) |
| Reduce validation to one pass over the cycle | [check_iff](WitnessValidate.lean) and [fair_iff](WitnessFair.lean) |
| Traverse both paths and their exact on-demand edge requests | [linked_validationWalk](Report.lean.in) |
| Check the final property mask and fairness options | [linked_accept](Accept.lean.in) |
| Relate the assembled verdict to Lean’s report builder | [build_iff](WitnessVerdict.lean) |
| Execute the complete report driver between edge requests | [linked_report_invoke](DriverInvoke.lean.in) |
| Relate the final return code and exact witness to Lean | [linked_buildResult](DriverComplete.lean.in) |
| Discharge all edge replies using an executable model handler | [linked_buildResult_with_handler](DriverCompose.lean.in) |

## Reconstruction ABI

[Builder.txt](Builder.txt) implements `lasso_reconstruct(Builder *)`. The two
architectures use the same [record layout](Path.h) and native calling
convention. Let `m` be the size of the accepted SCC. Let `n` count the
property marks followed by the marks for the selected fairness options,
as in [Snapshot.labels](WitnessResult.lean).

* Initialize `phase`, `mode` and `stamp` to zero. Set `anchor` to the
  selected vertex and `roots` to the component's `HashSet.toList` order,
  one `PathEdge` per vertex with zero marks. Set `numRoots = m`.
* Assign each vertex a stable, distinct non-null pointer. Its first two
  words are a visit stamp (initially zero) and the component tag `domain`.
  Reserve a non-null queue of at least `2*m` slots and output space for
  `(n+2)*(m+1)` pointers. Each capacity must be below `2^60`. All owned
  memory ranges must be disjoint.
* Initialize `control.src = anchor` and `control.top = control.base` at
  the start of the output space. Set `control.first` and `control.second`
  to null. Set exactly bits 0 through `n-1` in the two remaining-mark
  words, low word first. The builder handles up to 128 marks.
* For `BFS_PROBE` and `BFS_EXPAND`, return the row for `source` via
  `row` and `count`. Use the original successor order, restricted to the
  accepted SCC and the current candidate. Each entry contains the target
  pointer and the two words encoding its edge marks. Reenter the same
  function with the updated descriptor.
* At `CYCLE_READY`, the interval `[control.base, control.top)` contains
  Lean's `stitchCycleAt` result, including the final endpoint removal.
  The anchor word at offset 64 is unchanged. For a successful report,
  Lean prepends this anchor to that interval.

The BFS queue stores one vertex pointer and one parent pointer per slot.
The domain stamp and visit stamp are separate. A probe runs before expansion
of a layer, so a hit never forces the next layer to be generated. The same
queue can serve the stem, the first-edge search and the cycle connectors.

Reconstruction uses the retained successor rows of the accepted component
and its selected option marks. Validation uses the original successor
function for the stem and loop. For every loop edge, it also checks that
the reporting candidate admits the edge. A rejected witness triggers the
fallback in Lean's `checkSplit`.

## Validation ABI

[Driver.txt](Driver.txt) runs validation as one assembly entry point.
Initialize `Report.phase` and `Report.round` to zero and call `lasso_report`.
On `STEM_EDGE` supply ambient membership for the edge from `cursor.head[-1]`
to `cursor.target`. On `LOOP_EDGE` also supply restricted membership and
the three edge masks. The same call then resumes the walker. `ACCEPTED`
and `REJECTED` are terminal. The linked report proof starts from vectors
containing the stem and the exact cycle described by `stitchCycleAt`.

The [combined ELF](../Linked/check.py) also exports
`lasso_begin_report(Builder *, Report *)`, generated from
[Handoff.txt](Handoff.txt). Install the report's initial roots, stem,
packed option and group specification, counts and masks before the first
call. Keep them available while answering the builder. Each call that
leaves `Builder.phase != CYCLE_READY` asks for a builder row. On the first
call that leaves `Builder.phase == CYCLE_READY`, the wrapper has reset
`Report.round` and `Report.phase`, copied the loop pointers to offsets 48
and 56 and called `lasso_report`. Its status is already a validation
request or verdict. Use `lasso_report` for any remaining requests.
The phase field is essential because the two protocols share status codes.

The report needs a well-formed spec with at most 64 property marks,
64 options and 64 option marks. The stem and loop each contain fewer
than `2^60` pointers. [Descriptor.Valid](WitnessTransfer.lean) describes
the pointer equality and size requirements across these ranges.
[linked_handoff](BuilderHandoff.lean.in) starts at the builder's return
into the wrapper and follows the four stores and call into validation.
[linked_begin_report](BuilderAdapter.lean.in) covers the entire wrapper,
starting at its public entry. The wrapper reserves 64 bytes on the stack,
including space for the nested calls. Direct report calls reserve 32 bytes.
The `Rows` and `Edges` contracts require an executable handler at the
external caller's return address. Each request supplies memory containing
the actual source or endpoint pointers. Each requested pair belongs to
the stem or loop being validated, including the closing edge of the loop.
The model only has to decode pointers in these paths.
The caller chooses two predicates
over the caller and its private memory, `outer` for the wrapper and
`direct` for subsequent report calls. Reserve a reusable row buffer in
`outer`. The current row is part of this buffer when the model replies.
The wrapper preserves this region while writing the report descriptor.
[Building.beginReport](../Native/Bridge.lean.in) connects the public call
to the interned search continuation. It only asks the caller to handle
requests and to resume the search after the public verdict.

For the final verdict the proof
restores the original caller's registers and exposes the physical stem
and cycle as well as equality to Lean's `buildResult`.

The [combined test suite](Test.c) exercises this path for acceptance,
rejection on a stem or loop edge and an empty loop.

The linked search and stitch theorems describe executions that request
replies through the ABI. They quantify over all replies meeting the stated
memory and semantic conditions. The caller still has to implement these
replies, including the model's on-demand expansion. Proving the individual
routines and the tests here does not establish a linked implementation of
the entire `checkFair` entry point.
