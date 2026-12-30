# Running interned Lasso with a Veil model

`#temporal_check assembly {}` runs the host's x86-64 or ARM64
assembly. [emit.py](emit.py) takes the same instruction sources and
label renaming as the [linked proof](../Linked/check.py). It embeds
these, the C headers and the adapter in the compiled model's C file.
The resulting file participates in the model checker's build cache.
The default run needs Python 3.10 or later and the usual Veil compiler toolchain.

## Execution

[Rows.lean](../../Rows.lean) applies Lasso's fairness decomposition.
The [bridge](Bridge.c) invokes `lasso_branches` for branch decisions
and count accumulation. The [search adapter](Search.c) calls
`lasso_drive` for Streett search with fairness rechecks, or
`lasso_cross` for the feasibility and product passes. The assembly
requests a successor row by returning `EXPAND`. Veil computes just
that row. The adapter translates keys to stable pointers and grows
storage at the boundaries between calls.

For Streett expansion, [pruningRow_eq](../../Expansion.lean) lets Lean's
compiler replace the reference row with an equal one. When all steps
read the same state label, the adapter filters the outgoing property
transitions once. With one match, it shares the marks across the entire
row and skips the table that groups marks by target. With multiple
matches it preserves their order, including repeated targets, and
unions their marks exactly as Lasso does. The equality covers the
updated model table and fairness rechecks as well. A second rewrite,
[`marksToBitmask_eq`](../../Rows.lean), folds each mark set into a
bitmask without constructing a list. It applies only in the adapter.

### Keys at the compiled model boundary

The Streett search uses the model state ID and property automaton state
as its key. A single property can produce several pairs for the same
model state. For example, with `X p`, a step that leaves the model
unchanged can advance the automaton from waiting for the next step
to checking `p`. The two pairs need independent DFS status. Lean keeps
the usual table that maps Veil states to model IDs. The callback needs
no second hash table or reverse array for the pairs.

The first word of the compiled descriptor selects the representation.
Each field in this table is one unsigned 64-bit word. The first word of
an expansion request is always zero.

| Descriptor | Root | Expansion request | Successor |
|---|---|---|---|
| 4, Streett | model, property, hash | 0, model, property, restriction | model, property, hash, options, marks |
| 1 or 2, crossing | ID, hash | 0, ID, restriction | ID, hash, options, marks |
| 0, original Streett interface | ID, hash | 0, ID, restriction | ID, hash, options, marks |

The bridge exchanges one packed `ByteArray` in each direction per query,
including during witness recovery. It copies the request in one block.
The callback reads individual fields by word index. An expansion request
occupies 32 bytes for descriptor 4 and 24 bytes otherwise. Each successor
occupies 40 or 32 bytes respectively. [`packedRequest_eq`](../../Packed.lean)
proves that packing and reading preserve the length and every 64-bit
field, including masks with bit 63 set. The bridge checks the byte length
and copies the reply into a reusable native buffer before releasing the
Lean object. Configuration and the final answer still use `Array UInt64`.

For descriptor 4, use dense model IDs as assigned by `InternNat.internSys`.
The native adapter assigns path IDs to new pairs in first-seen order.
While each new pair's model ID equals the next path ID, a 48-byte
record holds the search fields and property ID. A gap or a second
property state at the same model ID ends this prefix permanently.
Later pairs use 64-byte records with an explicit model ID and a link
to the next record for that model ID. Only these records need a
directory of list heads. Its size depends on the largest model ID,
so a 64-bit state hash is unsuitable here.

[`Records.lean`](../../Records.lean) proves that the two representations
together give the same IDs and forward and reverse lookups as Lasso's
interner. It also proves that live record locations remain stable and
disjoint within the paged storage model. C layout assertions check
the offsets that the assembly reads. The hash determines the order of fairness
rechecks. Equality uses both key words, even if hashes collide. Duplicate
roots and successors retain their original order. Descriptor 3 is
reserved for branch control. The assembly entry points and the proof
interface for assembly models are unchanged.

On a hit the [witness adapter](Witness.c) uses the accepted component
and live DFS stack. The assembly routines recover a stem if necessary
and build the ordered loop. The path routines use compact indices for
their queues. [PairWitness.c](PairWitness.c) translates those indices
to and from the keys already stored in the search records. Veil answers
queries from the final model state table and projects the answer to
Veil states. There is no separate model-checking replay.

The command trusts the compiled model, route selection, C adapter,
allocation and conversion of results. The [Kraken theorem](../Outer/Binary.lean.in)
requires proofs about calls and data at these boundaries for a linked
assembly model. Comparing the bytes of the assembly routines to a
proof build checks the code present in the executable. It does not
verify the C calls or the addresses at which the executable loads.

## Checking a model written in assembly

See the [model interface](../Outer/README.md) and generated
[agent instructions](AGENT.md.in). Start with a trusted full proof
build for your architecture. The generated workspace fixes the
original model declaration in `LassoTarget.lean`. Its per-architecture
[theorem](Target.lean.in) requires a concrete program, a starting state
and a proof of the ABI for each selected property, plus finiteness.
The [checker](task.py) links `Actions.s` immediately after the checker,
at the original checker address. It compares the prefix against the
proof build and extracts the model bytes from the ELF load mapping.
`Proof.lean` supplies the implementation and proves the combined
encoding matches the linked program. The [final check](Verify.lean.in)
instantiates the theorem and rejects unexpected axioms.

Run the command regressions and workspace tests from the project root.

```sh
lake build VeilTest.Regression.AssemblyCompiled VeilTest.Regression.TemporalCheckAssembly
python3 -B Veil/Core/Tools/Assembly/test_workspace.py
dir=Veil/Core/Tools/LivenessMC/Assembly/Interned/Compiled
out=$(mktemp -d)
clang -std=c11 -O2 "$dir/RecordsTest.c" -o "$out/records" && "$out/records"
```

For a differential test on Linux, load the emitted C and assembly as a
shared library. Lean's interpreter looks up the boxed call by the name
of the Lean declaration, so the test exports that same function as
`l_native`. Link the compiled word writer for the interpreter as well.
The test checks the reply encoding and three property states at one model ID
across a page boundary. It compares search counts or full ordered product witnesses
for 160 graphs and 28 formulas, including rechecks and empty root lists.

```sh
dir=Veil/Core/Tools/LivenessMC/Assembly/Interned/Compiled
lake build Veil +Veil.Core.Tools.LivenessMC.Assembly.Packed:c.o.export
out=$(mktemp -d)
python3 -B "$dir/emit.py" > "$out/checker.c"
clang -shared -fPIC -O2 -Wl,-Bsymbolic -Dveil_lasso_interned=l_native \
  -isystem "$(lean --print-prefix)/include" "$out/checker.c" \
  .lake/build/ir/Veil/Core/Tools/LivenessMC/Assembly/Packed.c.o.export -o "$out/checker.so"
lake env lean --load-dynlib="$out/checker.so" --run "$dir/Test.lean"
```
