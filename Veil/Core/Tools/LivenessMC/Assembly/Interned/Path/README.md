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
| Interpret the retained component and selected options | [Snapshot.result_eq](WitnessResult.lean) |
| Check the initial state, both lengths and overlap | [linked_shape](Shape.lean.in) |
| Reduce validation to one pass over the cycle | [check_iff](WitnessValidate.lean) and [fair_iff](WitnessFair.lean) |
| Traverse both paths and their exact on-demand edge requests | [linked_validationWalk](Report.lean.in) |
| Check the final property mask and fairness options | [linked_accept](Accept.lean.in) |
| Relate the assembled verdict to Lean’s report builder | [build_iff](WitnessVerdict.lean) |
| Execute the complete report driver between edge requests | [linked_report_invoke](DriverInvoke.lean.in) |
| Relate the final return code and exact witness to Lean | [linked_buildResult](DriverComplete.lean.in) |
| Discharge all edge replies using an executable model handler | [linked_buildResult_with_handler](DriverCompose.lean.in) |

The BFS queue stores one vertex pointer and one parent pointer per slot.
The domain stamp and visit stamp are separate. A probe runs before expansion
of a layer, so a hit never forces the next layer to be generated. The same
queue can serve the stem, the first-edge search and the cycle connectors.

Reconstruction uses the retained successor rows of the accepted component
and its selected option marks. Validation uses the original successor
function for the stem and loop. For every loop edge, it also checks that
the reporting candidate admits the edge. A rejected witness triggers the
fallback in Lean's `checkSplit`.

[Driver.txt](Driver.txt) runs validation as one assembly entry point.
Initialize `Report.phase` and `Report.round` to zero and call `lasso_report`.
On `STEM_EDGE` supply ambient membership for the edge from `cursor.head[-1]`
to `cursor.target`. On `LOOP_EDGE` also supply restricted membership and
the three edge masks. The same call then resumes the walker. `ACCEPTED`
and `REJECTED` are terminal. The linked report proof starts from vectors
containing the stem and the exact cycle described by `stitchCycleAt`.

The linked search and stitch theorems describe executions that request
replies through the ABI. They quantify over all replies meeting the stated
memory and semantic conditions. The caller still has to implement these
replies, including the model's on-demand expansion. Proving the individual
routines and the tests here does not establish a linked implementation of
the entire `checkFair` entry point.
