# Assembly search with compiled Veil actions

After `#gen_spec`, use [`#model_check assembly {}`](../../../../../../../docs/ModelChecker-Guide.md#generating-an-assembly-proof-task)
for safety or [`#temporal_check assembly {}`](../../../../../../../docs/TemporalChecker-Guide.md#generating-an-assembly-proof-task)
for temporal properties. Both commands compile the model through Lean's C
backend and run the host x86-64 or ARM64 search loop. They also generate
an assembly proof workspace under `assembly/`. Give its `AGENT.md` to
an agent to replace the compiled model with a verified assembly plug-in.
Use `set_option veil.assembly.proofOnly true` to skip the native run.

**Lace.** The [compiled model](../../Assembly.lean)
interns fingerprints and generates one ordered successor row per expansion.
At index zero the [adapter](Bridge.c) calls C to request the row and
validate its one-based IDs. Later requests read the retained Lean array
directly in assembly. The adapter preserves duplicate positions and
releases the array on the next expansion or at shutdown. The FIFO records
the first root or parent and success index. On failure, Veil reconstructs
the states, labels and picks along that path.

Lean specializes the fingerprint function when it compiles each model.
The [index](../Index.lean) assigns consecutive IDs to first discoveries.
Small numeric fingerprints can use a direct array. Larger ones use the
hash map, which is also consulted for empty slots when the array grows.
This keeps IDs stable even when a fingerprint moves into the array's range.

The [frontier](../Frontier.lean) keeps concrete representatives only for
the current and next levels. The FIFO requests distinct roots in reverse
discovery order, then all further discoveries in increasing ID order.
The callback checks each requested ID before taking a state. The Lean
proofs relate this lookup to retaining every representative in a dense
array indexed by discovery ID.

The adapter reserves a zero-filled mapping before entering the FIFO.
Addresses stay fixed. Capacity starts at 2³⁰ distinct fingerprints, using
16 GiB of virtual address space plus 16 bytes per root and one reserved
word. Pages are populated on demand. If reservation fails, it tries smaller
capacities before starting. Exceeding capacity is an error. Root counts
and each row length must be below 2²⁴.

**Lasso.** [Veil](../../../../LivenessMC/Assembly.lean) applies state
constraints and checks properties in declaration order. The [compiled
model](../../../../LivenessMC/Assembly/Rows.lean) selects the fairness
route, interns states and supplies rows on demand. The [C adapter](../../../../LivenessMC/Assembly/Interned/Compiled/Bridge.c)
grows the search buffers and invokes Lasso's [assembly routines](../../../../LivenessMC/Assembly/Interned/README.md).
These perform branch dispatch, Streett DFS and fairness rechecks or
Dijkstra DFS for feasibility and product searches. They also build
the counterexample. Veil decodes the ordered stem and loop and projects
them onto the model states.

Each search can use up to 63 marks, including the latch mark on the
Dijkstra route. Fairness options and their marks together must fit in
64 bits on the Streett route. The adapter reports an error if either
bound is exceeded.

**Trust boundary.** The default commands trust the compiled model, C
adapters, memory management and host trace conversion. The Kraken proofs
assume a conforming plug-in. For example, [Lasso's theorem](../../../../LivenessMC/Assembly/Interned/Outer/README.md)
requires machine proofs for the callbacks and transfers between routines.
It gives the exact answer of `checkFairInterned` under those conditions.
The default command does not prove these obligations for compiled C.

## Checks

From the repository root, run the [command smoke test](../../../../../../../VeilTest/Regression/AssemblyCompiled.lean)
and the standalone Lace adapter tests.

```sh
lake build VeilTest.Regression.AssemblyCompiled
python3 Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compiled/test.py
```

The Python test checks both embedded FIFO bodies against the Lean sources,
runs the native callback and arena tests, and on Linux compares the linked
`veil_lace_fifo` bytes to an independent Clang assembly of the quotation.
After changing a FIFO quotation, run `python3 Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compiled/sync.py`
to refresh the embedded bodies.
