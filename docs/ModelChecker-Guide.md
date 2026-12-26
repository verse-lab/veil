# Veil Model Checker Guide

`#model_check` explores every reachable state of a finite instance of a Veil
module and checks each `safety` and `invariant` clause in every state it
reaches. This guide covers running the checker, reading its results, and
keeping searches small and fast. The specification language itself is
described in [DSL-Reference.md](DSL-Reference.md), and the model checking of
temporal properties with `#temporal_check` in
[TemporalChecker-Guide.md](TemporalChecker-Guide.md).

Use [`#model_check assembly`](#generating-an-assembly-proof-task) to
run the [generic sequential Lace checker](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/README.md)
in assembly with Veil's compiled actions. It also prints a prompt for an
agent to replace the actions with verified x86-64 or ARM64 assembly.
The [parallel C benchmark](../Benchmarks/GenericLace/README.md#a-matched-comparison-of-the-c-implementations)
and [specialized Paxos experiment](../Benchmarks/Paxos/README.md) run
separately and have different proof coverage.

## Running the Checker

```lean
#model_check { node := Fin 3 } { leader := 0 }
```

The first argument instantiates the module's types and `param`s; the second
gives concrete values for its theory (`immutable` fields). The theory can be
omitted when the module has none, but must be written (as `{}`) whenever
options follow, or the first option is parsed as the theory.

Type arguments that follow from the module's `instantiate` constraints can be
left as holes. With `instantiate nset : TSet node nodeSet`, the element type of
the container is determined by `node`, so `nodeSet := OrdList _` suffices, and
a bare `nodeSet := _` picks Veil's default container for that class. Holes are
filled through `@[default_instance]`: Veil's own containers (`TSet`,
`TMultiset`, `TMap`) are covered, while instances of your own classes need the
attribute to take part.

```lean
#model_check { node := Fin 3, nodeSet := OrdList _ }
```

`#model_check` runs whenever the file is elaborated, including during
`lake build`. To check that a module can be executed without starting a search,
use `#gen_executable`.

To build a module's model checker without running it, typically in another
file, use `#mc_config` and name the module before the instantiation:

```lean
#mc_config Paxos { node := Fin 3 } { leader := 0 }
```

The module must already have executable definitions from `#gen_executable` or
`#model_check`, possibly in an imported file. The VS Code extension runs the
resulting binary; see its [README](../editors/vscode/README.md).

Two things differ from checking a module. 
- When the module has no theory, options can directly follow the instantiation, without `{}` for the theory: `#mc_config Ring { node := Fin 3 } (maxDepth := 10)`. 
- `sequential` and `parallelCfg` are not accepted, since whether the search runs in parallel is chosen each time the binary runs: the VS Code extension passes it to the binary as arguments, from its settings.

### Execution Modes

| Command | Behavior |
| --- | --- |
| `#model_check` | Starts in the interpreter and compiles the model in the background; once the binary is ready (and no violation has been found yet), the search restarts with it |
| `#model_check interpreted` | Interpreter only; best for small instances |
| `#model_check compiled` | Compiled binary only |

### Options

Options follow the theory, e.g.
`#model_check { node := Fin 3 } {} (maxDepth := 5) (sequential := true)`.

| Option | Default | Effect |
| --- | --- | --- |
| `maxDepth` | `0` (no bound) | Stops after this many transitions from the initial states; the search is then incomplete |
| `sequential` | `false` | Runs a single-threaded search instead of the parallel one |
| `parallelCfg` | one subtask per core | Tunes the parallel search (`numSubTasks`, `thresholdToParallel`, `numSubSteps`) |
| `fingerprintType` | `Nat` | Type of the stored state fingerprints; `UInt64` keeps the full hash but uses more memory |
| `seenSet` | `TreeMapShard` | Map type of the shards of the parallel search's seen set, which also records how the search first reached each state; `HAMTMapShard` is usually faster but uses more memory per state |

The `#model_check` docstring describes `fingerprintType` and `seenSet` in
detail.

For two experimental visited maps, add both imports
alongside `public import Veil` in a `module` file.

```lean
public import Veil.Util.CachedMapShard
public meta import Veil.Util.CachedMapShard
```

Pass `(seenSet := HashMapShard)` to use `Std.HashMap` for the parallel
search log. It can speed up lookups at the cost of copying buckets when
merging a layer with a shared map.

With `(seenSet := CachedMapShard)`, each shard keeps
its HAMT log and adds 65,536 fingerprint slots after 1,024 entries. This costs
about 512 KiB per active cache on a 64-bit machine, plus any copies during
merges. A slot hit requires equality of the whole fingerprint. Misses use
the HAMT. The cache preserves the fingerprint collision assumptions of
`HAMTMapShard`. [The comparison script](../Benchmarks/CachedMapShard/run.py)
measures the tradeoff on two models.

### Theory Assumptions

Before exploring, the checker evaluates the module's `assumption`s on the given
theory, and reports an `assumption_failure` without searching if one fails.
Append `assumptions_hold_by <tactic>` to also prove them at elaboration time.

The checker tests only the instance and theory you provide. It does not
enumerate other theories or type-class instances, so a passing run is a test,
not a proof.

## Generating an assembly proof task

Inside a Veil module, put the following after `#gen_spec`. Substitute your
instantiation and theory as for a regular safety check.

```lean
#model_check assembly { node := Fin 3 } { leader := 0 }
```

This experimental command runs a native check and exports `assemblyModel`
in the module's namespace. Use a Lean file starting with `module` and
`public import Veil`, as for compiled checks. The usual compiler emits C
for the model, including its initial states, transitions, state constraints,
safety checks, assertions and deadlock policy. A small adapter interns
fingerprints as they are discovered. The assembly FIFO owns traversal,
duplicate detection and the discovery log. On failure, compiled Veil code
uses the logged indices to recover the trace and picks.

The command also creates `assembly/<qualified declaration>/` and prints
the proof target and verification commands. Give the generated `AGENT.md`
to an agent. The workspace contains a shared model proof and separate
`Actions.s`, `Proof.lean` and fixed `Check.lean` files for both architectures.
Re-elaboration preserves edits. If another source or an older template
already occupies the directory, choose a new name with `as`.

The default run trusts the [compiled model and C bridge](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compiled/README.md).
It requires no assembly submission or Kraken installation. The separate
plug-in verification step checks the theorem against a linked ELF.
`set_option veil.assembly.proofOnly true` generates the task without running
the native checker. Use `set_option veil.assembly.workspaceDir "my-tasks"`
to change the directory or `""` to suppress file generation. The proof
tools disable both execution and generation when re-elaborating the model.
For several configurations, give each one a name.

```lean
#model_check assembly { node := Fin 3 } { leader := 0 } as threeNodes
#model_check assembly { node := Fin 4 } { leader := 0 } as fourNodes
```

Start with [Flip](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Example/Flip.lean) for
an example without parameters or a theory. From the Veil repository root,
you can try the complete workflow with the supplied solution.

```sh
tool=Veil/Core/Tools/Assembly/lace.py
example=Veil/Core/Tools/ModelChecker/Concrete/Assembly/Example
model="$example/Flip.lean"
task=assembly/Flip.assemblyModel
python3 "$tool" init "$model" Flip.assemblyModel

# For this worked example only, supply the completed files.
cp "$example/Common.lean" "$task/"
for isa in X64 Arm64; do
  cp "$example/$isa/Actions.s" "$example/$isa/Proof.lean" "$task/$isa/"
done

python3 "$tool" check "$model" Flip.assemblyModel --arch x86_64
python3 "$tool" check "$model" Flip.assemblyModel --arch arm64
```

For your own model, use the workspace printed by Lean. The `init` command
above is for manual setup. The task includes the model name, exact commands,
register conventions, proof obligations and a worked example. You can
start with one architecture. A suggested prompt follows.

> Read AGENT.md in the task directory. Implement the x86-64 action code
> and prove the generated theorem. Leave the owner model, correctness
> statement and search loop unchanged. Compute successors on demand.
> Run the full check and report the ELF path, theorem and axioms.

The default location is `assembly/<qualified declaration>`. The helper
refuses to overwrite existing work. Pass the same `--out directory` to
`init` and `check` to choose another location. In a project using Veil as
a Lake dependency the usual helper path starts with `.lake/packages/veil/`.
Use Python 3.10 or later, Git, Clang and LLD on Linux. Run the commands
in the project root. The first check builds the pinned Kraken and the
generic proof library under `.lake/`. Each full check elaborates the model
file again, so remove expensive unrelated commands from the file if needed.

### What the agent proves

The owner fixes the declaration and initial states. The agent supplies
`Common.lean` with the representation and ordered successor specification,
then `Actions.s` and `Proof.lean` for each selected architecture. In the
example, the generated statement, with namespaces shortened, is

```lean
theorem linked_correct :
    letI := LaceImage.layout
    let initial := LaceTarget.roots.map Submission.pack
    encoding (prog LaceImage.code) = some LaceImage.bytes ∧
    MatchesLace Flip.assemblyModel initial.length
      (Returns (prog LaceImage.code) Submission.keys initial)
```

The first conjunct ties the assembly, including the generic FIFO, to the
entire linked `lace` symbol. The second requires a legal call and the exact
same decoded result as sequential Lace for every 64-bit fuel value and
legal placement of the buffers. The equality includes the counterexample
and picks. See [the full contract](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Specification.lean)
and [the proof obligations](../Benchmarks/GenericLace/README.md#model-and-memory-obligations).
The ordered initial list may be empty or contain duplicates.

The model's captured safety predicates determine when the assembly
returns a failure marker. The proof must also account for assertion
failures, termination and deadlocks. In [Flip](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Example/Common.lean),
the key 16 represents `bit = true`. The row tests that key before
executing `toggle`, which implements the property `clear`. On failure the
Lean decoder uses the first-discovery log to reconstruct the path and
identify the reason. It only re-executes transitions along that path.

### Optimizing the search algorithm

The generated task preserves the exact sequential algorithm. For a
different traversal use the [semantic safety contract](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Semantic.lean).
An implementation chooses its result representation, decoder and a
sufficient budget. For every legal call the decoded result must satisfy
Veil's `ResultSound` on the constrained system. In particular a returned
trace must follow real transitions and exhibit the reported violation.
A safe answer must rule out every reachable violation and require valid
assumptions. Only budgets below the promised bound may be inconclusive.
There is no requirement to match the first trace, picks, count or search
order of Lean.

[ReferenceSound](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/ReferenceSound.lean)
proves that Lean and the generic FIFO satisfy the same safety guarantee
for models meeting the ordered-row and storage hypotheses. Each complete
`lace.py check` also derives and audits the
[`reference_and_fifo` theorem](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compare.lean.in)
automatically for the selected safety model and linked function.
The [register-based Flip example](../Benchmarks/GenericLace/Fast/README.md)
uses this independent target. Its decoder reads the two returned state
keys. A separate optional proof shows exact agreement for this particular
example.

```sh
python3 Benchmarks/GenericLace/Fast/test.py --proof-only
python3 Benchmarks/GenericLace/Fast/test.py --exact
```

### Checking linked code

Only the full `check` verifies the final theorem and audits its axioms.
The intermediate checks `--until target`, `--until common` and
`--until image` help debug individual stages. The default ELF contains
a callable function without process startup code. Pass `--elf path` to
check the function in an unstripped application binary after linking it.
The ELF reader, the instruction encoders, the loader and the host code
that prepares memory remain outside the Kraken proof. Review agent-written
Lean as code before running it.

The task uses the sequential fail-fast policy with Nat fingerprints and no
depth cutoff. A model must satisfy its assumptions. The two ISA encoders
currently support a subset of instructions. This command does not run the
resulting assembly as the backend of a regular `#model_check`. For
labelled actions in Lasso, use [`#temporal_check assembly`](TemporalChecker-Guide.md#generating-an-assembly-proof-task).

## Reading the Result

| Output | Meaning |
| --- | --- |
| `✅ No violation (explored N states)` | No violation in the N distinct states reached. This covers every reachable state only if no `maxDepth` was set: a depth-bounded search prints the same message |
| `❌ Violation: safety_failure (violates: p)` | A reachable state violates `p`; the trace leads to it from an initial state |
| `❌ Violation: deadlock` | A reachable state has no successors and does not satisfy `termination` (see below) |
| `❌ Violation: assertion_failure` | An `assert` failed, or a `require` failed in a called procedure |
| `❌ Violation: assumption_failure (violates: a)` | The theory violates assumption `a`; nothing was explored |

The search stops at the first violation. Progress and action-coverage
statistics are shown live in the InfoView widget.

## Deadlocks and Termination

A reachable state without successors is reported as a deadlock unless it
satisfies the module's `termination` clause:

```lean
termination [allDone] ∀ p, done p
```

Without a `termination` clause, any state may stop, so no deadlock is ever
reported; write `termination false` to report every state without successors.
*Only the first `termination` clause is used.* It affects deadlock reporting
only: it adds no transitions and does not check that the system eventually
terminates.

## State Constraints

```lean
state_constraint [bounded] msgCount ≤ 5
```

A state that violates a `state_constraint` is dropped as soon as it is
generated: it is not counted, not checked against invariants, and not
expanded. A state whose successors are all dropped therefore has no successors,
and is reported as a deadlock unless `termination` holds in it.

## Set-Valued State

Declare a set-valued field through a carrier type that implements `TSet`, and
pick the carrier when instantiating:

```lean
type node
type nodeSet
instantiate nodes : TSet node nodeSet
individual pending : nodeSet

-- ...

#model_check { node := Fin 3, nodeSet := Std.ExtTreeSet (Fin 3) } {}
```

`TSet` provides membership (`∈`, `contains`), `empty`, `isEmpty`, `insert`,
`remove`, `union`, `diff`, `intersection`, `filter`, `map`, `filterMap`,
`count`, `ofList`/`toList`, `subsets`, and `TSet.isSubset`. Carriers include
`Std.ExtTreeSet`, `OrdList`, and `OrdArray`. `TMultiset` (carrier
`TMapMultiset`) has the same membership interface and also counts
multiplicities; use it only when multiplicity matters.

Choices over sets enumerate only what they need: `{ x // x ∈ s }` ranges over
the elements of `s`, and `{ t // TSet.isSubset t s }` over the subsets of `s`.
Use these types with `pick` and `:|` instead of ranging over a whole type.

A constrained choice can also retain a proof for a later operation. For
example, with `messages : List (Option Nat)` and a `selected : Nat` field:

```lean
let m : { m // m ∈ messages } :| h : m.val.isSome
selected := m.val.get h
```

This chooses from the collection and filters it by the predicate, as the
form without `h` does. Traces show the chosen value under its source name,
such as `m = some 7`; the proof is not an additional choice. See
[Proof Bindings](DSL-Reference.md#proof-bindings) for the other forms and
the scope of proofs about mutable state.

## Field Representations

By default, relation fields are stored as `Std.ExtTreeSet`s and function fields
as `Std.ExtTreeMap`s. `veil_set_field_representation` changes this for all
relation fields or all function fields of a module, and must come before
`#gen_state`:

```lean
veil_set_field_representation relation Veil.ArrayAsFinset
veil_set_field_representation function Veil.ArrayAsFinmap
```

| Representation (relation / function) | Notes |
| --- | --- |
| `Std.ExtTreeSet` / `Std.ExtTreeMap` | Default |
| `Veil.ArrayAsFinset` / `Veil.ArrayAsFinmap` | Dense arrays over a `FinEncodable` domain; suit small domains, but large product domains make every state big |
| `Veil.BitVecAsFinset` / `Veil.BitVecAsFinmap` | Packed bit vectors; the map version also needs a finitely encodable codomain |
| `Veil.CanonicalField` | Plain functions; a simple baseline |

For a custom array index type, derive `Veil.FinEncodable` directly:

```lean
inductive Key (node : Type) where
  | local (n : node)
  | pair (src dst : node)
  | global
deriving Veil.FinEncodable
```

`Key node` requires `[Veil.FinEncodable node]`. Deriving also supports structures
and empty types; recursive and indexed inductives are unsupported. Non-deterministic choices and
field updates still need `Enumeration`.

A representation changes how states are stored, not which states are
reachable, so the explored-state count stays the same. It does not affect
`TSet` carriers. See `VeilTest/SetFieldRepresentation.lean` for examples.

## Constant Functions and Relations

A function or relation that never changes, such as quorum membership in Paxos,
can be declared in three ways:

```lean
immutable relation member (a : acceptor) (q : quorum)  -- theory field
param member : acceptor → quorum → Bool                -- module parameter
instantiate pm : PaxosMember acceptor quorum           -- type-class field
```

The compiled checker treats them differently. An `immutable` field is part of
the theory value, which the checker receives at run time: actions read it from
the theory and call it through a closure, which the compiler can neither
inline nor simplify. A `param` or a type-class field is a parameter of the
module's definitions that is fixed when `#model_check` is elaborated, so the
generated code calls the concrete function directly. A condition built only
from such constants, with no state and no action parameter in it, e.g.
`∀ q1 q2, ∃ a, member a q1 ∧ member a q2` where `member` is a constant, is then evaluated once for the whole
search instead of once per state.

When actions and invariants evaluate the constant many times per state, as
Paxos does in `∀ a, member a Q → …`, calling the constant through closures costs more search time.
The gap is larger when a `require`, invariant, or `state_constraint` mentions
only constants, since `immutable` re-evaluates that condition in every state.

Prefer `param` for a plain constant and `instantiate` for one that comes with
assumptions (see [DSL-Reference.md](DSL-Reference.md)); `assumption`s may refer
to either. This only concerns the model checker: for verification, all three
are uninterpreted symbols constrained by the module's assumptions.

For quorums in particular, `Veil/Frontend/Std.lean` provides `Quorum α` (every
majority of `α`) and `MinQuorum α` (the majorities of minimal size) as bit-vector sets, with `a ∈ q` as membership
and the usual set-like notation (e.g., `{0, 1}`) as display. To use them, declare
the quorum type abstractly and assume only membership, then pick the concrete type
when model checking:

```lean
type acceptor
type quorum
instantiate mem : Membership acceptor quorum

assumption [quorum_intersection] ∀ (q1 q2 : quorum), ∃ a, a ∈ q1 ∧ a ∈ q2

-- ... `∀ a ∈ Q, ...` in actions and properties ...

#model_check { acceptor := Fin 3, quorum := MinQuorum (Fin 3), ... }
```

`Examples/TLA/Paxos.lean` and `Examples/TLA/MultiPaxos.lean` are written this way.

## Keeping Searches Small and Fast

- Start with `#model_check interpreted` on the smallest interesting instance;
  use the default mode for larger ones.
- Choose from the actual collection (`{ x // x ∈ s }`) rather than a whole
  type, and prefer `let x :| P` over `pick` followed by `assume`.
- Prefer imperative actions to `transition`s, which are much slower to execute.
- Declare constant functions and relations as `param`s or type-class fields
  rather than `immutable` components (see above).
- Bound otherwise unbounded models with `state_constraint`.
- When time or memory is the bottleneck, try other field representations,
  `fingerprintType`, or `seenSet`. Compare settings on the same instance and
  machine, separate compilation time from search time, and check that the
  explored-state count does not change.
- To time the compiled checker outside the elaborator, set
  `veil.modelChecker.buildOnly`: `#model_check` then builds its binary and,
  instead of running it, reports where it is (a copy in `.lake/model_checkers`,
  as for `#model_check X …`) and the time of each build phase.
  `scripts/bench-model-check.py` does this for a set of specifications and
  times the binaries at several thread counts;
  `scripts/bench-model-check-report.py` tabulates the results.
- To see the code that the compiled checker runs without building it, set
  `veil.modelChecker.irOnly`. See its description for details.
- If exhaustive search is out of reach, `#simulate` runs random walks instead
  (see [DSL-Reference.md](DSL-Reference.md)).
