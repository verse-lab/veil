# Lasso assembly

The optimized checker is an iterative Tarjan search. The actual loops are
[SCC/X64/Engine.s](SCC/X64/Engine.s) and [SCC/Arm64/Engine.s](SCC/Arm64/Engine.s).
Every model supplies one operation, `lasso_edge(vertex, cursor)`. It
computes the indexed product edge and missing acceptance marks on demand.

## What must be proved

Read the [generated theorem](SCC/Check.lean.in) and [semantic contract](Cycle/TemporalResult.lean).
A successful result establishes the selected property on all runs.
A counterexample describes a real violating run. The theorem permits
different traversal orders and different valid witnesses.

| Question | Source |
| --- | --- |
| Which properties are selected? | [Captured model](../LassoInput.lean), [product obligations](Cycle/Packed/ProductPlugin.lean) |
| How are instructions checked? | [Word program](SCC/Program.txt), [simulation](SCC/SccRun.lean) |
| Which theorem covers the machine call? | [SysV](SCC/X64/SccCallX64.lean), [AAPCS64](SCC/Arm64/SccCallArm64.lean) |
| How are multiple roots and answers checked? | [Search](SCC/SccSearch.lean), [certificates](SCC/SccCertificate.lean) |
| How do I run a worked proof? | [Rotor](SCC/README.md) |

Kraken verifies the linked machine calls for completed word executions.
The semantic result requires an accepted rank certificate or witness.
The worked example also proves completion for its concrete bounds. General
termination and successful certificate production remain open.

The [compiled model and temporal product](../Assembly.lean) use a
[trusted C bridge](SCC/Compiled/Bridge.c). The default run skips independent
certificate validation. See the [command guide](../../../../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
and [shared tools](../../Assembly/README.md).
