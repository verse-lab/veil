# Flip safety check in registers

Run from the repository root with the [native prerequisites](../README.md).

```sh
python3 Benchmarks/GenericLace/Fast/test.py
```

By default this checks x86-64 and ARM64. On a matching Linux host the
script also compiles the Lean reference, runs all three checks and prints
timings.

* `--arch x86_64` or `--arch arm64` selects one architecture.
* `--proof-only` links the standalone walker and checks its semantic proof.
  This skips the FIFO comparison and timing.
* `--exact` additionally checks a separate [exact agreement proof](Exact.lean.in)
  for Flip. This works with either mode.

## What the proof guarantees

[Semantic.lean](../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Semantic.lean) defines `Checks model sufficient recover returns`.
The model fixes the assumptions, constraints, initial states, transitions
and safety properties. The implementation chooses its traversal, return
format, decoder and a sufficient 64-bit budget. The contract leaves the
order of counterexamples and the reported exploration count unspecified.

For each fuel value, legal calls must exist and every legal call must
return the proved words. Exhaustion is allowed only below the sufficient
budget. Any completed answer must satisfy Veil's `ResultSound` on the
constrained system and the following requirements.

* A counterexample starts in an allowed initial state and follows valid
  labelled transitions to a state exhibiting the reported violation.
  Its fingerprint must match. Assertion failures must include the actual
  failing step. Other violations have no failing step.
* A failed assumption check reports exactly the nonempty list of failed
  assumptions and has no trace. All other answers require valid assumptions.
* A safe answer rules out invariant violations, deadlocks and assertion
  failures at every reachable state. Cancellation and early termination
  cannot serve as safe answers.

`Checks.conclusive` proves that every sufficient budget produces a
completed answer and that it reports safety exactly when the model is
safe. This statement makes no reference to the sequential search loop.

## Why two return words suffice

[Flip](../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Example/Flip.lean) has one initial state and one action.
The assembly routine `lace_fast(fuel, root)` starts at packed key 8.
Each iteration checks the budget, tests `clear` on the current key,
then executes `toggle` by XOR with 24 if the check passed. The previous
and current keys stay in registers. Flip reaches a violation before
revisiting a state, so this search needs neither a FIFO nor a visited set.

The two returned words are zero on fuel exhaustion. On failure they
contain the parent and failing keys. One edge is the complete trace for
this model. [Edge.lean](Edge.lean) decodes both states, uses the sole
transition label and recovers the violation reason and picks from the
model. [Walk.lean](Walk.lean) checks the initial state, toggle and
violation directly against Flip. It proves that fuel 2 suffices. A
different model would need a new proof that the traversal and trace
format suffice.

## Proof and timing boundaries

In benchmark mode the script links both `lace` and `lace_fast` into one ELF
per architecture.
The [x86-64](X64/FastProof.lean) and [ARM64](Arm64/FastProof.lean)
`linked_correct` theorems check the walker's encoding against the extracted
bytes and prove `Checks Flip.assemblyModel 2 recoverEdge Returns` under the
corresponding Kraken calling convention. The FIFO gets its own
`MatchesLace` proof. [Compare.lean.in](../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compare.lean.in) also derives
`reference_and_fifo` from that proof using the model-independent
[ReferenceSound.lean](../../../Veil/Core/Tools/ModelChecker/Concrete/Assembly/ReferenceSound.lean) bridge. The host ELF also contains
the [compiled reference and decoders](Reference.lean.in). The Lean and C
compilers, C harness, ELF extraction and timing procedure are outside the
Lean proofs.

[Bench.c](Bench.c) checks the assembly on six budgets through `UINT64_MAX`.
All timings use fuel 2, the two expansions needed for Flip. The bounded
Lean reference uses `Nat.repeat` over the entire budget, including any
steps after termination.

The harness warms up every path, rotates their order and reports median
process CPU time per call over 11 batches. The two measurements have
different scopes.

* **Full result**, 10,000 calls per batch. Compiled Lean runs
  `Flip.assemblyModel.check`. The assembly functions take the packed
  root and use their respective compiled Lean decoders. All three paths
  validate the fingerprint, invariant name, trace and picks.
* **Search only**, one million calls per batch. The two assembly routines
  return packed keys. The harness sums the failing keys without decoding.

Both timings include zeroing the FIFO workspace and exclude build time,
proof checking and process startup. They describe this small workload on
the machine running the script.
