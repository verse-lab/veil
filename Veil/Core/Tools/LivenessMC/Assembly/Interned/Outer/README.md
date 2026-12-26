# Connecting a model to native Lasso

Start with `Complete.binary_veil` in [Binary.lean.in](Binary.lean.in).
Its namespace is `GenericLasso.Interned.X64.Complete` or
`GenericLasso.Interned.Arm64.Complete`. The inputs are a Veil enumerable
transition system, a liveness property, a model program, and a starting
machine state. The conclusion says execution reaches the exit PC and
the answer decoded from registers and memory is **equal to
`checkFairInterned sys p`**. Equality includes the exploration count on
success, or the exact ordered stem and loop on a violation.
[Native.Correct](../Native/Fair.lean.in) also gives the original semantic
guarantee over runs of the system, including the correspondence between a
reported lasso and a violating run.

## Build and inspect

Run from the repository root on Linux. On x86-64, set `SYSROOT` to an
AArch64 Linux sysroot and put `qemu-aarch64` on `PATH` for both targets.

```sh
python3 -B Veil/Core/Tools/LivenessMC/Assembly/Interned/Linked/check.py \
  --arm-sysroot "$SYSROOT"
```

Omit the sysroot option for the native target alone. Open the printed
build directory and select `X64` or `Arm64`. The generated
`SingleImage.lean` describes the instruction range extracted from the ELF.
`OuterBinary.lean` is the instantiated theorem. The script runs differential
tests, proves encodings and checks the Lean proofs. Its `--images-only`
option deliberately skips the algorithm proofs. The smaller
[check.py](check.py) in this directory tests branch scheduling and
reconstruction in isolation.

## What the model implementation must establish

1. Place your instructions after `SingleImage.code` and provide a Kraken
   well-formed layout for the whole program. [Placement](Link.lean.in)
   needs the same checker start address and instruction widths at checker
   indices. `Complete.installed` proves that its executions carry over to
   the larger program. The checker byte equality covers the checker
   range. Bind the model instructions to their own linked bytes as well
   when certifying a particular executable. The C test harness and ELF
   loader are outside the machine theorem.
2. Select the property and its generated automaton, fairness options and
   masks at specialization time. `pruneApplicableNat p.isEdgeAtom p.φ`
   selects both the [entry and decoder](Complete.lean.in). No restriction
   to one value of this test is required. The model must provide correctly
   labelled transitions in the original order, including duplicates.
   Expansion is requested online. The closed key domain and capacities
   in the proofs describe available storage. They do not supply a
   precomputed transition relation.
3. Build the [Start](Installed.lean.in) proof. It describes actual ABI
   calls in the combined program. The model is responsible for allocation,
   expansion, and instructions transferring control between routines.
   A callback obligation uses `Eventually (step1 image)` from the state
   left by the preceding return. It requires the caller's saved registers,
   return address, stack and disjoint memory to survive the call.
   Defining a Lean function for the desired row alone leaves this
   obligation open.
4. Prove finite reachability of the original system, as in Veil's own
   correctness theorem. Supply enough storage for the finite domain,
   rows, pending work and witnesses. An overflow or a failed allocation
   cannot be interpreted as a successful verification.

The table describes the common native calling conventions.

| Operation | x86-64 System V | AArch64 AAPCS64 |
| --- | --- | --- |
| First five integer arguments | RDI, RSI, RDX, RCX, R8 | X0 through X4 |
| Two-word result | RAX and RDX | X0 and X1 |
| Entry stack and saved registers | Kraken `SysV.Call` | Kraken `AAPCS64.Call` |

Both routes use [lasso_branches](Branches.h). Start with verdict, total
and delta zero, cursor 3 and stop equal to the number of branches plus
3. A returned code of at least 4 requests the zero-based branch
`code - 4`. Resume with that code as the cursor and the returned total.
An empty branch contributes a delta. A witness ends the search
immediately. A final code of 0 means empty and 1 means a witness.
Code 2 requests fallback, which [no_retry](OuterResult.lean) rules out
on completed pruning runs. Code 3 means counter overflow. The proof
requires the branch count plus three and each running total to fit in
64 bits.

## Pruning route

* [Native.Start](../Native/Seed.lean.in) begins with an empty interner.
  Supply every initial state, in order, through `lasso_intern`. Empty and
  repeated roots are valid. `Native.intern_targets` handles a successor
  row with the same table. [Pool](OuterPool.lean) provides the invariant
  for indexed tables over a closed domain.
* [SearchCall](../Native/Search.lean.in) fixes the compiled property and
  product roots. Construct its host with `Complete.host`. Implement
  [Supplies](../Prune/Model.lean.in) for first-pass rows and restrictions
  selected by committed bits. The linked `lasso_drive` filters candidate
  membership, performs DFS and processes the pending queue.
  [Initial.Ready](../Prune/Initial.lean.in) gives the reserve bound in
  terms of the number of keys and `Budget.perVertex`.
* A direct hit supplies a frame path. A restricted hit uses the
  [BFS and emitter](StemReady.lean.in) to recover the exact stem in the
  original graph. Provide the [cycle and validation](../Path/README.md)
  row handlers and preserve the report vectors for
  [Native.readResult](../Native/Decode.lean.in). The decoder reads
  system IDs through the reverse table.

### One expansion callback for both passes

Use [Complete.Provider.job](Provider.lean.in) to construct
`Native.SearchCall` with `Pool.State` and a single
[Driver.Rechecks](../Prune/Recheck.lean.in) implementation. The callback
reads the committed bits at pass offset 136. Zero selects the first-pass
behavior. `Provider.unrestricted` proves that this also answers a
restricted call with zero committed bits, preserving the row order,
marks, options and updated table.

`Supplies` quantifies over every key in the arena, including IDs the
current table has yet to assign. Use `Provider.store` to reserve a size
word next to the table and row scratch. Save the size returned by
`lasso_intern` and read it with `Provider.read_size`. For an assigned ID,
`Provider.assigned` gives the key in the reverse array. For an unassigned
ID, `Provider.unassigned` gives the exact answer without a table read.
Start from an empty system row and empty state label, keep the table
unchanged and apply the usual product expansion. Totalization introduces
a stuttering step, so the resulting product row may contain successors.
Only the logical call count advances.

## Crossing route

* [OuterCross](OuterCross.lean) derives two tasks for each fairness
  disjunct. The first is a feasibility test on the latched system. An
  empty test contributes zero and skips the product. A hit runs the
  latched product. An empty product contributes its Dijkstra count.
* Use a separate [Cross.Port](../Cross/Api.lean.in) for each call. Its
  `admit` predicate fixes the permitted caller state and private memory,
  so repeated disjuncts can resume at different PCs. For a single
  re-entry site, [Port.fixed and Port.restore](../Cross/Result.lean.in)
  tie the final return to the original stack, registers and caller frame.
  [Invoke](CrossCycle.lean.in) supplies the continuation with the exact
  search equality proved for this call. The entry points and header use
  [Pass.h](../Pass.h). For `lasso_cross`, the `cycle`, `spec`
  and `options` fields hold the base, top and end of a stack of 24-byte
  root records. On EXPAND write the target pointers and edge marks for
  the requested vertex and re-enter at phase 1. The terminal phases are
  EMPTY (0) and FOUND (3).
* A hit retains the DFS frames. [Readback](../Cross/Readback.lean)
  identifies the open range from the last root and the live cursor.
  [Cross.regions](../Cross/Result.lean.in) separates reusable storage
  from the frame needed on return. [Complete.storage](Adapter.lean.in)
  proves pointer uniqueness and row bounds from the live slot indices
  and supplied expansion bounds. Provide nonzero vertex pointers.
  [Complete.reuse](Adapter.lean.in) releases the selected vertices'
  status words for BFS. Their previous live indices are bounded by the
  live height, which can serve as the initial visit stamp. Reserve a
  separate tag word at offset 8 per vertex. Retain the stack and live
  slots in the builder's caller frame.
* Supply the builder with the SCC rows. Its current descriptor requires
  a root vector in Lean's `HashSet.toList` order, even when the mark
  count is positive and the traversal starts at the anchor.
  [Complete.report](Adapter.lean.in) exposes the resulting frame to the
  last branch call. [Cross.readResult](CrossRead.lean.in) follows the
  links at offset 48 in 80-byte DFS frames, reads the anchor and loop
  from the builder and projects away the latch bit.

## Representation limits

[Space](../Loop/PassTrace.lean) requires
`(limit + 1) * 80 < 2^64` and `(limit + 1) * degree < 2^60`. Both
searches require fewer than 64 search marks and fewer than `2^61` roots.
On the crossing route the mark count includes the latch. The pruning
arena also requires at most 64 option and option-mark bits in total.
The [path builder](../Path/README.md) supports 128 combined marks and
requires a queue of at least twice the SCC size and a cycle buffer of
at least `(marks + 2) * (size + 1)` words. Its queue and buffer lengths
must each be below `2^60`. These are representation and capacity
conditions on a concrete run. A larger instantiation may need a larger
arena even with the same model code.
