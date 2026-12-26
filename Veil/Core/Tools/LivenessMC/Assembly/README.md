# Lasso assembly

## Lasso's interned DFS and fairness algorithms

[`#temporal_check assembly {}`](../../../../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
runs the interned checker on the host. [Veil](../Assembly.lean) checks
the selected properties in order. The [compiled model](Rows.lean) selects
the fairness route, interns states and supplies labelled rows on demand.
The [C adapter](Interned/Compiled/Bridge.c) calls the assembly routines
from [Search.c](Interned/Compiled/Search.c) and [Witness.c](Interned/Compiled/Witness.c).
These calls use the same [assembly source](Interned/Linked/check.py)
as the Kraken proof build.

The [linked Lasso theorem](Interned/Outer/Binary.lean.in) proves equality to
`checkFairInterned sys p` and the semantic result for the original Veil
system. It covers both choices of Lasso's fairness router on x86-64 and
ARM64. Start with the [proof map](Interned/README.md) and the [model
interface](Interned/Outer/README.md). The default command trusts the
compiled model and C adapter, including storage management, transfers
between routines and result conversion. The theorem requires a proof of
these operations for a particular model program.

## FIFO with an accepting-cycle monitor

The [theorem for the linked FIFO binary](Cycle/Packed/templates/Check.lean.in)
covers a different algorithm.
For every selected property, the assembly call returns and its log decodes
to an answer satisfying [`m.Sound`](Cycle/TemporalResult.lean). This is the
same predicate that `interned_sound` establishes for Lean Lasso. Success
means every run satisfies the property. Failure means the reported stem
and loop describe a violating run at every time index.

The generic search uses Lace's FIFO. It first explores prefixes. At each
edge it can also save the source as the start of a candidate cycle. From
then on it tracks which acceptance sets are still missing. Returning to
the saved vertex after visiting all required sets proves a violation.
The first-discovery log supplies both the prefix and the cycle.

| Component | x86-64 | ARM64 |
| --- | --- | --- |
| FIFO instructions | [CodeX64](../../ModelChecker/Concrete/Assembly/CodeX64.lean) | [CodeArm64](../../ModelChecker/Concrete/Assembly/CodeArm64.lean) |
| Monitor instructions | [Monitor.s](Cycle/Packed/X64/Monitor.s) | [Monitor.s](Cycle/Packed/Arm64/Monitor.s) |
| Monitor proof | [KernelX64](Cycle/Packed/X64/KernelX64.lean) | [KernelArm64](Cycle/Packed/Arm64/KernelArm64.lean) |
| Generic call theorem | [CycleX64](Cycle/CycleX64.lean) | [CycleArm64](Cycle/CycleArm64.lean) |

The [finite key space](Cycle/Packed/Domain.lean) bounds the number of
expansions. The [proof](Cycle/Correctness.lean) shows that the maximum
64-bit fuel word always suffices and the [decoder](Cycle/Packed/Recover.lean)
recovers a real witness from the returned log. The theorem needs no
premise about the search completing or a certificate passing.

A plug-in implements `lasso_edge(vertex, cursor)` on demand. The
[product obligations](Cycle/Packed/ProductPlugin.lean) cover initial
vertices, outgoing edges, property atoms and missing acceptance marks.
The packed format supports 4,095 product vertex IDs and four marks.
Tracking pairs of vertices can require quadratic space for fixed marks.
The [Linux runner](Cycle/Runner.c) reserves about 4 GiB of virtual address
space and uses pages on demand. The host allocation and reporting code
are outside the machine theorem.

[Give an agent the generated task](../../../../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
or run the [Rotor example](Cycle/Example/Rotor.lean) from the repository root.

```sh
python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/test.py
```

## Experimental linear-space search

The `--scc` proof task runs [Tarjan SCC search](SCC/README.md) with the
same edge interface as the FIFO monitor. This experimental algorithm has
a separate, conditional machine proof. General termination and successful
certificate production for Tarjan remain open. See the [shared tools](../../Assembly/README.md).
