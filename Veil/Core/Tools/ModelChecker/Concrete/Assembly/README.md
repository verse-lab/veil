# Lace assembly

The two Kraken program quotations contain the complete sequential FIFO.
Read `fixed` in [CodeX64.lean](CodeX64.lean) or
[CodeArm64.lean](CodeArm64.lean). The model implements the operation at
`lace_next` and jumps back to `lace_accept`. Each call returns one successor
key, zero at the end of a row, or one for a violation.

## What must be proved

Start with [`binary_correct`](Compare.lean.in). The linked function returns
a conclusive answer satisfying the [same safety predicate](Semantic.lean)
as sequential Lace at maximum fuel. The [exact equality](Specification.lean)
is proved separately in the [generated theorem](templates/Check.lean.in).
For every fuel word, decoding a legal machine call gives exactly the result
of sequential Lace, including the trace and nondeterministic picks. The
encoding equation ties this statement to the linked ELF.

| Question | Source |
| --- | --- |
| Which system, assumptions and checks are used? | [Captured Veil model](../LaceInput.lean), [row semantics](Refine.lean) |
| How does the search work? | [FIFO and discovery log](Fifo.lean), [all roots and ordered rows](Explore.lean) |
| How does a failure become a trace? | [Recovery](Recovery.lean), [decoder proof](Decode.lean) |
| Which machine steps implement the loop? | [x86-64](DriverX64.lean), [ARM64](DriverArm64.lean) |
| What does the caller observe? | [SysV](CallX64.lean), [AAPCS64](CallArm64.lean) |
| What must a model supply? | [Provider contract](Protocol.lean), [Flip example](Example/Common.lean) |

The [compiled-model adapter](../Assembly.lean) and [C bridge](Compiled/README.md)
run the same FIFO. The private-memory theorem lets a provider maintain
a disjoint stack or cache. The compiled adapter is trusted. The Flip
plug-in has a separate machine proof.

See the [command guide](../../../../../../docs/ModelChecker-Guide.md#generating-an-assembly-proof-task)
and [shared tools](../../../Assembly/README.md).
