# Linear-space SCC search for Lasso

The sequential x86-64 and AArch64 functions implement the same iterative
Tarjan search. The only model operation is `lasso_edge(vertex, cursor)`.
It computes one outgoing edge of the product of the model with the
negated property. No graph, reachable set, property table, or answer
is computed ahead of time. The engine is identical across properties,
numbers of roots, and models.

[`#temporal_check assembly {}`](../../../../../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
runs this engine with a [trusted compiled model](../../../ModelChecker/Concrete/Assembly/Compiled/README.md)
and generates a workspace for the full product. The example below uses
the smaller state-eventuality interface for Rotor.

## Use an existing plug-in

From the repository root, initialize the SCC task and supply the
[existing Rotor plug-in](../Cycle/Packed/Example) without editing its files.

```sh
cycle=Veil/Core/Tools/LivenessMC/Assembly/Cycle
model=$cycle/Example/Rotor.lean
name=Rotor.temporalAssemblyModel
task=assembly/$name-scc
python3 "$cycle/cycle.py" init "$model" "$name" --scc
cp "$cycle/Packed/Example/Common.lean" "$task/"
for isa in X64 Arm64; do
  cp "$cycle/Packed/Example/$isa/Actions.s" "$cycle/Packed/Example/$isa/Proof.lean" "$task/$isa/"
done
python3 "$cycle/cycle.py" check "$model" "$name" --scc --arch x86_64 --run --prove-run 16
python3 "$cycle/cycle.py" check "$model" "$name" --scc --arch arm64
```

Use `--run` on the Linux host architecture. For Branch use
`model=$cycle/Packed/Branch/Branch.lean`, `name=Branch.temporalAssemblyModel`,
the files under `$cycle/Packed/Branch`, and six slots. To supply a full
TGBA product with fairness or action atoms, pass `--product` alongside
`--scc` to both commands. The generated brief describes the same
[model obligations](../Cycle/Packed/ProductPlugin.lean) as the packed
cycle search. `--elf FILE` checks an unstripped executable with the
entire function, including its provider, under the symbol `lasso_scc`.

## What the proof establishes

* The [generated theorem](Check.lean.in) binds Kraken to the exact ELF
  symbol and its layout. The [x86-64](X64/SccCallX64.lean) and
  [AArch64](Arm64/SccCallArm64.lean) call theorems use SysV and AAPCS64
  respectively. They include the return instruction, both return words,
  the final table, and the untouched caller frame. Every completed run of
  the [word interpreter](SccRun.lean) gives such a machine execution.
  Each access must be aligned and in bounds for the interpreter to succeed.
  The proof works for arbitrary allocation addresses and scratch registers.
* [Search](SccSearch.lean) threads the table and counter through an arbitrary
  list of roots. A checked search produces the native calls and a result
  satisfying [the same semantic contract as Lean Lasso](../Cycle/TemporalResult.lean).
  State counts and the choice of a valid witness may differ.
* `--run` obtains a native certificate. [The Lean reader](SccCertificate.lean)
  checks ranks or validates a concrete walk. Every accepted answer is sound
  even for an arbitrary producer. The CLI rejects invalid certificates.
  Positive validation scans the outgoing edges of closed vertices again.
  Failure validation reads only the witness rows. The C recovery procedure
  proposes a walk and has no authority to certify it.
* `--prove-run N` additionally asks the Lean kernel to prove completion
  with N slots and up to one million abstract instructions per root.
  `Completed.lean` proves that these particular root calls yield a conclusive
  answer with the reported verdict. This is practical for small instances.
  [The integration test](test.py) discharges these bounds for Rotor and
  Branch on both ISAs. The generic theorem does **not** prove termination
  or certificate acceptance for every input. An out-of-bounds execution
  or exhausted interpreter budget has no such proof. The native loop has
  no fuel check and requires a well-formed model and adequate storage.
* The runtime relies on the encoder, ELF extraction and loading, root
  export, memory allocation, and execution of the host and Lean code.
  Proof audits allow only `propext`, `Quot.sound` and `Classical.choice`.

## Algorithm and interface

[Program.txt](Program.txt) defines 69 operations. [program.py](program.py)
renders the executable Lean program. [X64/emit.py](X64/emit.py) and
[Arm64/emit.py](Arm64/emit.py) render the assembler and Lean simulation
proofs. The checker verifies the generated assembler matches the checked-in
engines byte for byte before binding to the actual linked ELF.

```c
LassoAnswer lasso_scc(LassoNode *base, uint64_t root, uint64_t serial);
```

Use the layout in [Recover.h](Recover.h). Start with a zeroed arena and
serial 1. Keys are nonzero vertex IDs times eight. At the edge label the
vertex and zero-based cursor are in RAX/R11 or X7/X8. The provider jumps
to `lasso_resume` with the target key ORed with the required acceptance
marks **missing** on that edge in bits 27–30, or zero to end the row.
The engine uses bits 3–26 for keys. Existing packed plug-ins use bits 3–14,
so the generated task preserves their 4,095-ID limit. The wide stream
validator and benchmark handle up to 16,777,215 nonzero IDs.

The node address is `base + 64 * id` in bytes. Zero status means unseen,
one means closed, and larger values are live discovery numbers. Each
64-byte node also stores lowlink, previous live vertex, DFS parent, next
edge index, incoming mask, accumulated mask and final component rank.
Active registers hold the current cursor and accumulated mask. Descending
saves those two words. A live edge lowers lowlink and intersects the mask.
A child that remains live merges its lowlink, mask and incoming edge into
its parent. A closed child contributes no internal edges to its parent.

On discovering a component root, a zero mask means a nonempty accepting
component. A sentinel bit is set until the first internal edge, so a
singleton with no self-loop cannot satisfy acceptance even with zero
required marks. Otherwise the loop removes the component from the live
stack, assigning one fresh rank and a common missing mask to its members.
Across components the ranks strictly decrease along edges. Within a rank
there must be a required mark missing from every edge. A cycle cannot
strictly decrease its rank, so no cycle can cover all required marks.

* `{0, serial}` means continue with the next root and this serial.
* `{anchor, top}` with nonzero anchor reports an accepting component.
  Stop immediately. The parent chain reaches an initial vertex. Follow
  the live stack from top through anchor inclusive to enumerate the SCC.
  Recovery finds paths to edges supplying outstanding marks and back to
  the anchor, with at most five breadth-first passes within the SCC.

The search needs O(V + E) indexed edge queries, including one terminator
per reached vertex, and one 64-byte slot per **possible encoded ID**.
Choose dense IDs. Sparse encodings reserve space up to the largest ID.
Recovery uses O(V) extra memory. The cost of computing each indexed edge
depends on the plug-in.

## Wide streams and verification

For a different provider, [verified_search](SccVerified.lean) relates
the sequence of native calls to `out.v ≠ 0 ↔ m.ViolatingRun p` given
a completed word execution and an accepted stream certificate. The
positive [coverage proof](SccStreamProof.lean) and negative
[realization proof](SccWalkProof.lean) specify the connection between
the edge stream and the product graph. Both are model-parametric.

[The Paxos benchmark](../../../../../../Benchmarks/GenericLasso/Paxos/README.md) compares the generic engine with
compiled Lean Tarjan and times the compiled Lean certificate validators.
Its external C bridge is a benchmark adapter. The machine theorem
`verified_call_with_private` permits a stack and mutable cache described
by a private invariant. The provider must reestablish that invariant and
preserve the complete search table and caller data at every edge request.
Register-only providers satisfy the memory requirement directly. The
standalone proof checks the generic symbol under the provider contract.
The C adapters have no proof of that contract.

```sh
scc=Veil/Core/Tools/LivenessMC/Assembly/SCC
python3 "$scc/test.py"
python3 "$scc/test_scc.py" --trials 3000
python3 Benchmarks/GenericLasso/Paxos/run.py --samples 7
```
