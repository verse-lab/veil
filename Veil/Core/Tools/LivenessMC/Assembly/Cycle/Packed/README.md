# A shared assembly checker for temporal properties

Start with [the setup commands](../../../../../../../docs/TemporalChecker-Guide.md#generic-assembly-cycle-search).
Give an agent the generated `AGENT.md`. The two worked plug-ins use
[Rotor](Example/Common.lean) and [Branch](Branch/Common.lean).

A plug-in answers one question. Given the encoded product vertex and
an index, what is the corresponding outgoing edge? Its answer depends
only on those inputs. The assembly proof quantifies over arbitrary values
of the monitor key, outer cursor, live registers, and memory.
The agent also supplies the state encoding, a projection back to Veil
states, and a local proof that the edge routine implements the selected
properties. The plug-in has no queue, visited set or witness code.

## Code shared by all models

| Operation | x86-64 | AArch64 |
| --- | --- | --- |
| FIFO, discovery and predecessor words | [CodeX64](../../../../ModelChecker/Concrete/Assembly/CodeX64.lean) | [CodeArm64](../../../../ModelChecker/Concrete/Assembly/CodeArm64.lean) |
| Track cycles, update acceptance marks and test closure | [Monitor.s](X64/Monitor.s) | [Monitor.s](Arm64/Monitor.s) |
| Kraken proof for any conforming edge routine | [KernelX64](X64/KernelX64.lean) | [KernelArm64](Arm64/KernelArm64.lean) |
| Vertex input and edge output | rax | x7 |
| Edge index | r11 | x8 |

On entry to `lasso_edge`, the vertex is a nonzero 12-bit ID multiplied
by eight. On exit to `lasso_resume`, return zero past the end or the
following packed edge.

| Bits | Edge returned by plug-in | Internal monitor key |
| --- | --- | --- |
| 0–2 | Zero | Zero |
| 3–14 | Target vertex ID | Current vertex ID |
| 15–26 | Zero | Saved vertex ID or zero before tracking |
| 27–30 | Required marks absent from this edge | Required marks still missing |
| 31–63 | Zero | Zero |

The [shared monitor](Packed.lean) considers two choices per edge before
tracking. Continue the prefix or save the current vertex and begin a
cycle with this edge. When tracking, it intersects the outstanding mask
with each new edge's missing mask. A return to the saved vertex with
no missing marks is accepting. The initial edge guarantees a nonempty
cycle, even with no marks. The FIFO explores these alternatives in
order. It only records the first parent of each distinct key.

## What the proof checks

1. [StatePlugin](StatePlugin.lean) handles state eventualities.
   [ProductPlugin](ProductPlugin.lean) handles the product for the full
   negated formula. Both prove the same [Solution](Solution.lean).
   The general interface requires a proof of the actual product equations,
   which can be expensive to establish for Lasso's automaton construction.
   The worked examples exercise the state-eventuality interface.
2. [Refinement](Refinement.lean) proves local edge equations suffice for
   the cycle monitor, including all required marks. [Rows](Rows.lean)
   relates indexed calls to ordered expansion. [Domain](Domain.lean)
   proves the alignment, storage bounds and closure of the key space.
   Its abstract list of legal keys occurs only in proofs.
3. [Path](../Path.lean) follows the machine's discovery log.
   [Recover](Recover.lean) decodes the path into a stem and a nonempty
   repeating cycle. The Lean proof relates every position of the
   reported witness to a violating infinite run.
4. [The generated theorem](templates/Check.lean.in) checks the encoding
   of the entire linked function, including the plug-in, and proves the
   [semantic result](../TemporalResult.lean) for each selected property.
   The verifier checks the layout at the actual ELF address and audits
   the theorem for unexpected axioms. The same contract permits a
   different search or witness in an independently optimized checker.

The machine proof starts with legal storage and initial keys. The ELF
reader, instruction encoding correspondence, system loader, initial-key
export, C memory allocation and copying, and Lean runtime remain trusted.
The assembly search is sequential. It never calls Lean to expand a state.
The [benchmark](../../../../../../../Benchmarks/GenericLasso/Packed/README.md) includes a scaling experiment and describes
the difference between product vertices and packed search keys.
