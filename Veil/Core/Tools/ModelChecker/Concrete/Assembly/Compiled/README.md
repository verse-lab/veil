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
The [C adapter](Bridge.c) passes those IDs to the assembly FIFO. The FIFO
records the first root or parent and success index. On failure, Veil
reconstructs the states, labels and picks along that path.

The adapter reserves a zero-filled mapping before entering the FIFO.
Addresses stay fixed. Capacity starts at 2³⁰ distinct fingerprints, using
16 GiB of virtual address space plus 16 bytes per root and one reserved
word. Pages are populated on demand. If reservation fails, it tries smaller
capacities before starting. Exceeding capacity is an error. Root counts
and each row length must be below 2²⁴.

**Lasso.** The [compiled product](../../../../LivenessMC/Assembly.lean)
combines the model and the automaton for each negated property. The
[SCC adapter](../../../../LivenessMC/Assembly/SCC/Compiled/Bridge.c) caches the latest row and
can regenerate it after a DFS backtrack. All roots for one property share
a 1 GiB node table with 2²⁴ − 1 usable IDs. Four marks fit directly on
an edge. For more acceptance sets, the product vertex tracks the next
required mark. A violating run is recovered as a stem and a closed walk.

**Trust boundary.** The default commands trust the compiled model, C
adapters, memory allocation and trace recovery. Kraken proofs for the
generic loops assume a conforming plug-in. They do not prove these C
callbacks or certify the default run. The proofs permit private memory
for a model stack or cache, as long as every request restores its
invariant and preserves the checker and caller data. The Lean theorem
`reportedLoop_correct` proves the conversion from a projected closed walk
to Lasso's trace format at every time index. Correct recovery of the walk
itself remains a separate obligation in this path.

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
