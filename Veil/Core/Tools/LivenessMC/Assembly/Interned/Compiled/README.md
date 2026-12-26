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
that row and assigns stable IDs. The adapter translates IDs to
pointers and grows storage at the boundaries between calls.

On a hit the [witness adapter](Witness.c) uses the accepted component
and live DFS stack. The assembly routines recover a stem if necessary
and build the ordered loop. Veil answers their row queries from the
final intern table, decodes the product IDs and projects the answer
to Veil states. There is no separate model-checking replay.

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
```

For a differential test on Linux, load the emitted C and assembly as a
shared library. Lean's interpreter looks up the boxed call by the name
of the Lean declaration, so the test exports that same function as
`l_native`. It compares search counts or full ordered product witnesses
for 160 graphs and 28 formulas, including rechecks and empty root lists.

```sh
dir=Veil/Core/Tools/LivenessMC/Assembly/Interned/Compiled
out=$(mktemp -d)
python3 -B "$dir/emit.py" > "$out/checker.c"
clang -shared -fPIC -O2 -Wl,-Bsymbolic -Dveil_lasso_interned=l_native \
  -isystem "$(lean --print-prefix)/include" "$out/checker.c" -o "$out/checker.so"
lake env lean --load-dynlib="$out/checker.so" --run "$dir/Test.lean"
```
