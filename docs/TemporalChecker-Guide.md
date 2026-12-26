# Veil Temporal Checker Guide

`#temporal_check` explores every infinite run of a finite instance of a Veil
module and checks the module's `temporal` properties on each of them. Its
docstring describes the command in detail; this guide covers fairness,
reading the results, and keeping checks small. Temporal properties are
described in [DSL-Reference.md](DSL-Reference.md#temporal-properties); the
arguments and execution modes shared with `#model_check` in
[ModelChecker-Guide.md](ModelChecker-Guide.md).

## Running the Checker

```lean
temporal [electsLeader]
  (∀ n, ∀ next, 𝒲ℱ (send n next)) ∧ (∀ s, ∀ n, ∀ next, 𝒲ℱ (recv s n next)) →
    ◇ ⌜ ∃ l, leader l ⌝

#temporal_check { node := Fin 3 }
```

The search runs on a single thread. Veil proves in Lean that its verdicts are
correct: if no violation is found, every run satisfies the property, and a
reported violation is a real run of the instance.

## Generating an assembly proof task

After `#gen_spec`, use `assembly` in the same position as `interpreted`
or `compiled`. Put any property selection before it.

```lean
#temporal_check assembly { node := Fin 3 }
#temporal_check [electsLeader] assembly { node := Fin 4 } as fourNodes
```

The experimental command captures the concrete theory, constrained model
and selected property formulas. Without `as` it defines
`temporalAssemblyModel` in the current namespace. **The default runs the
assembly SCC checker** with Veil's model and temporal product compiled
through Lean's C backend. As for compiled checks, start your Lean file
with `module` and `public import Veil`. The checker interns vertices as
it encounters them and evaluates rows on demand. It handles multiple
roots, fairness and deadlock stuttering. Products with more than four
acceptance sets track the next required mark in the vertex.

The command generates `assembly/<qualified declaration>-scc-product/`.
Give its `AGENT.md` to an agent to implement the model, property atoms
and acceptance marks as an optimized assembly plug-in. The generated
`Check.lean` in each architecture directory fixes the theorem for the
selected properties. The commands printed by Lean verify this workspace
with `--scc --product`. Re-elaboration preserves edits. Use
`set_option veil.assembly.workspaceDir "my-tasks"` to change the directory
or `""` to suppress file generation.

The default run trusts the [C bridge, compiled model and host recovery](../Benchmarks/GenericLace/Assembly/Compiled/README.md).
It skips the independent certificate pass and needs no agent or Kraken
installation. `set_option veil.assembly.proofOnly true` generates the
workspace without executing the checker. The proof tools disable execution
and generation during model elaboration. The native adapter supports
16,777,215 product IDs. The proof workspace currently supports 4,095
product IDs and up to four acceptance sets.

| Version | What executes | What agrees with Lean |
| --- | --- | --- |
| Ordinary `#temporal_check` | Lasso in Lean | Reference result for the default interned route |
| `#temporal_check assembly` | Assembly Tarjan loop with a compiled Veil model and Lasso product | Native verdict and trace using a trusted C bridge |
| `lace.py` with `--temporal --interned` | Assembly actions, property masks, DFS control and a fairness operation, with a Lean frame handler | Complete result, including counts and exact witness |
| `cycle.py` | Assembly accepting-cycle search over packed keys, one call per property | All runs satisfy the property, or the returned witness describes a violating run |
| `cycle.py --scc` | Assembly Tarjan search, one call per initial vertex, with certificate validation in Lean | Every accepted verdict is sound. Small instances can also prove completion for the linked calls |

The SCC workflow uses a single record per encoded vertex. The packed
cycle search can be fast on small products, but tracks many possible
cycle starts. Both take the same edge plug-in. To preserve the reference
algorithm choose `--interned`. Omit that flag from the `lace.py` command
for an intermediate task that only replaces the actions.

The examples below use Linux, Python 3.10+, Lean via Lake, Git, Clang
and LLD. Run them from the Veil repository root. A project using Veil
through Lake will usually find the helpers under `.lake/packages/veil/`.
The first check builds the pinned Kraken library. Use `--run` on the
host architecture only. On ARM64 Linux move that flag to the ARM64
command. To check a deployed unstripped ELF, replace `--run` with
`--elf path`. Only run agent-written Lean and native code you trust.

### Same interned DFS and fairness algorithm

[Rotor](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Example/Rotor.lean)
starts with either value of `ready` and alternates the phase. The first
property requires a high phase eventually. The second also requires
`ready` at that time. Both searches below use this same Veil declaration.

```sh
base=Benchmarks/GenericLace/Assembly
tool=$base/lace.py
model=$base/Temporal/Cycle/Example/Rotor.lean
name=Rotor.temporalAssemblyModel
example=$base/Temporal/Interned/Rotor
task=assembly/$name-interned
python3 "$tool" init "$model" "$name" --temporal --interned

# Install the worked solution in the newly generated task.
cp "$example/Common.lean" "$example/Predicates.lean" "$task/"
for isa in X64 Arm64; do
  for file in Actions.s Proof.lean Labels.s LabelProof.lean; do
    cp "$example/$isa/$file" "$task/$isa/"
  done
done

python3 "$tool" check "$model" "$name" --temporal --interned --arch x86_64 --run
python3 "$tool" check "$model" "$name" --temporal --interned --arch arm64
```

The first property holds with four explored product states. For the
second, writing each state as `(phase, ready)`, the stem is `[(false,
false)]` and the loop is `[(false, false), (false, false), (true, false)]`.
The repeated state and loop rotation are part of the equality.

The [generated theorem](../Benchmarks/GenericLace/Assembly/Temporal/Interned/templates/Complete.lean.in)
checks the bytes of four symbols in the same ELF. Its final conjunct is

```lean
solve model (fairDfsWith (machineLoop segments) mix) predicates actions = model.check
```

* `lasso_next` computes a labelled successor, including action arguments.
* `lasso_label` returns the truth values of up to 64 atoms per property.
  Query `q` takes the state key and returns state and Enabled bits. Query
  `q + 1` takes the action label and returns taken bits. Atom i uses bit i.
  For example, [Pulse](../Benchmarks/GenericLace/Assembly/Temporal/Example/Predicates.lean)
  uses bits 0, 1 and 2 for Enabled toggle, taken toggle and the state bit.
  The proof compares the entire labelled step with Veil's `sysStepOf`.
* `lasso_dfs` branches on replies from the frame handler to request edge
  lookup, push, update or pop and to return exhausted or found.
  [Execution](../Benchmarks/GenericLace/Assembly/Temporal/Interned/Execution.lean)
  describes the Kraken instruction steps between handler calls.
* `lasso_mix` intersects the live regions and unions the marks on internal
  edges. [FairScan](../Benchmarks/GenericLace/Assembly/Temporal/Interned/FairScan.lean)
  uses arbitrary-precision Lean operations when the masks exceed one word.

The [equality proof](../Benchmarks/GenericLace/Assembly/Temporal/Interned/EndToEnd.lean)
covers the initial search, fairness pruning, reconstruction and Lasso's
fallbacks. This version is a hybrid. Lean still constructs the automaton,
interns states, maintains frames and strongly connected components, prunes
candidates, and reconstructs the witness. The assembly and C adapters
between the verified segments and the Lean handler remain trusted.
`--run` loads the verified library into Lean. The check stops at the
first failing property, just like the owner's `model.check`.

### Linear-space SCC search

Use the [SCC workflow](../Benchmarks/GenericLace/Assembly/Temporal/SCC/README.md)
to run the iterative Tarjan loop in x86-64 or AArch64 assembly.
`--scc` works with both edge interfaces described below. An existing
plug-in can reuse its `Common.lean`, `Actions.s` and `Proof.lean`
files unchanged. Generate a fresh task so its statement refers to the SCC
routine. For example, try Rotor from the repository root.

```sh
cycle=Benchmarks/GenericLace/Assembly/Temporal/Cycle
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

The checker asks for edges on demand. A positive result leaves a rank
and a missing-mark mask in each closed node. Lean checks the ranks on
outgoing edges, ruling out any cycle covering all required marks. A
negative result leaves an accepting component. The host reconstructs a
walk and Lean checks its edges, closure and marks before reporting a
counterexample. Certification requires no stored graph.

The generic Kraken theorem covers complete machine calls for successful
bounded executions of the word program. It does not guarantee completion
or certificate acceptance on all inputs. On small models, `--prove-run N`
also proves these facts in the Lean kernel for the requested properties
with N slots, including the reserved zero slot and unused IDs.
The [Paxos benchmark](../Benchmarks/GenericLace/Assembly/Temporal/SCC/Paxos/README.md)
separates search time from validation and uses a wider, external C edge
provider. The proof of the engine there is conditional on the provider contract.

### Generic assembly cycle search

`cycle.py init` without `--scc` generates a
[plug-in task](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/README.md).
The checker already
implements the work queue, discovery and parent log, choice of cycle
start, acceptance test, mark accumulation, and witness reconstruction.
An agent edits `Common.lean` and the target's `Actions.s` and `Proof.lean`.
The assembly computes **one outgoing product edge** from a vertex and
an index. The model proof connects that operation, the initial keys and
the state encoding to the actual Veil declaration. Keep the generated
`Witness.lean` and `Check.lean` unchanged.

The same machine code supports two proof interfaces.

* The default [state eventuality interface](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/Plugin.lean)
  covers properties of the form ◇P with a state atom P. The plug-in
  enumerates all constrained successors when P is false, with stuttering
  on deadlock. When P holds, there are no edges in the violating product.
* For other formulas, pass `--product` to both `init` and `check`.
  [ProductPlugin](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/ProductPlugin.lean)
  uses Lasso's product of the model with the transition-based generalized
  Büchi automaton for the negated property. This includes fairness,
  enabledness and action atoms. Prove a closed domain containing the
  roots, an injective vertex encoding on that domain, and the outgoing
  edges with their missing acceptance marks. A solution must fit the
  bounds below. The default task directory for this mode ends in `-product`.
  Lean checks the generic theorem with these hypotheses. Establishing
  the concrete product equations can require manual proofs about Lasso's
  automaton builder. In particular, reduction alone stalls on opaque hash
  operations. The two complete examples use the first interface.

Try the default interface on Rotor. Use a fresh directory for each task.

```sh
cycle=Benchmarks/GenericLace/Assembly/Temporal/Cycle
tool=$cycle/cycle.py
model=$cycle/Example/Rotor.lean
name=Rotor.temporalAssemblyModel
example=$cycle/Packed/Example
task=assembly/$name-packed
python3 "$tool" init "$model" "$name"
cp "$example/Common.lean" "$task/"
for isa in X64 Arm64; do
  cp "$example/$isa/Actions.s" "$example/$isa/Proof.lean" "$task/$isa/"
done
python3 "$tool" check "$model" "$name" --arch x86_64 --run
python3 "$tool" check "$model" "$name" --arch arm64
```

[Branch](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/Branch)
has two actions and a self-loop. Use `example=$cycle/Packed/Branch`,
`model=$example/Branch.lean` and `name=Branch.temporalAssemblyModel` for
a second plug-in. The [regression](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/test.py)
checks the full ELF proofs and compares the checker bytes of both builds.
The shared portion is 289 bytes on x86-64 and 256 bytes on AArch64.
The plug-ins are 30 and 41 bytes on x86-64 and 32 and 36 bytes on AArch64
for Rotor and Branch respectively.

The [monitor](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/Packed.lean)
can save the current vertex when taking an edge. Returning to that
vertex after collecting all required marks closes a violating cycle.
The assembly FIFO explores both choices, saving or continuing. The
[refinement proof](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/Refinement.lean)
shows that the packed operations implement this algorithm for any graph
and encoding satisfying the local plug-in obligations. All transitions
are computed on demand. Only the roots and a storage bound are exported
from Lean to start the search.

The packed layout allows **4,095 nonzero product vertex IDs** across the
selected properties and **four acceptance marks** per property. Codes
may be reused between properties when the equations agree. There must be
fewer than 2²⁴ roots per property and fewer than 2²³ edges per vertex.
The Linux runner reserves about 4 GiB of virtual address space plus root
storage and touches pages on demand. The saved vertex can cause quadratic
growth in discoveries. For example, a 1,024-vertex chain generates
524,800 keys. See the [scaling experiment](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/Bench/README.md).

The [semantic contract](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/TemporalResult.lean)
uses the same two guarantees as `checkFairInterned_empty_unsat` and
`checkFairInterned_nonEmpty_sat`. The theorem `interned_sound` proves
this for Lean. For the optimized binary, `linked_correct` proves the
following for every selected property and every legal call.

* A passing answer means every infinite labelled run of the constrained
  model satisfies the selected formula.
* A failing answer gives a real run violating that formula. At every
  position i, `lassoAt stem loop.tail i` must give that run's state.
  The checker may return any such witness.
* Only budgets smaller than the implementation's sufficient bound can
  be inconclusive. The FIFO proof uses the size of the key space plus
  one. It requires a finite reachable system and satisfied assumptions.

The C wrapper calls the linked `lace` function once for each property.
The search runs without Lean callbacks. [Path.lean](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Path.lean)
proves that reading the parent words yields a path of real edges.
[Recover.lean](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Packed/Recover.lean)
splits that path into the stem and repeating cycle and proves the
resulting state sequence describes a violating run. The state projection
is the only model-specific part of this decoder. The trusted boundary
includes ELF extraction, the instruction encoders, runtime setup,
C transfer of the parent path and display of the result.

Rotor explores six keys for `high` and reports the path
`[32, 131112, 131104]` for `readyHigh`. Branch reports `[32, 131104]`
for its idle counterexample. See the [three-way benchmark](../Benchmarks/GenericLace/Assembly/Temporal/Compare/README.md).

**Optional specialization.** Passing `--custom-monitor` to both commands
creates a separate task ending in `-cycle`. It keeps the FIFO but lets
the author replace the monitor layout, row logic and witness decoder.
The [specialized Rotor example](../Benchmarks/GenericLace/Assembly/Temporal/Cycle/Example)
assumes the phase alternates. Its performance is specific to that
submission. Any replacement must still prove the same semantic contract.
The [additional AArch64 regression](../Benchmarks/GenericLace/Assembly/Temporal/Emulation/README.md)
covers this older example and the interned assembly routines.

### Actions only

The assembly implements `lasso_next(state, index)`. One call returns a
word representing a labelled successor, or zero past the end. Compute each
answer on demand. A state key and each labelled output must fit in one
64-bit word apiece. Lasso retains the full states. The function can use
the same input key for two states if their ordered lists of labelled
successors are identical. The proof covers every state and cursor. It preserves
order, duplicates and the arguments of every successful action. Distinct
actions that reach the same state can give different fairness results.
Lasso computes state and edge atoms and adds stuttering at dead ends.

[Pulse](../Benchmarks/GenericLace/Assembly/Temporal/Example/Pulse.lean)
starts with a false bit. It can toggle the bit or idle. Weak fairness of
toggle implies that the bit eventually becomes true. Without fairness,
idling forever is a counterexample.

[TwoRoots](../Benchmarks/GenericLace/Assembly/Temporal/Example/TwoRoots.lean)
uses the same actions with two initial states and a different property.
The [integration test](../Benchmarks/GenericLace/Assembly/Temporal/test.py)
reuses the assembly and both proof files unchanged. It checks the new
theorem against the function linked into a C program.

```sh
tool=Benchmarks/GenericLace/Assembly/lace.py
example=Benchmarks/GenericLace/Assembly/Temporal/Example
model="$example/Pulse.lean"
name=Pulse.temporalAssemblyModel
task=assembly/$name
python3 "$tool" init "$model" "$name" --temporal

# For Pulse only, install the supplied solution in the new task.
cp "$example/Common.lean" "$task/"
for isa in X64 Arm64; do
  cp "$example/$isa/Actions.s" "$example/$isa/Proof.lean" "$task/$isa/"
done

python3 "$tool" check "$model" "$name" --temporal --arch x86_64 --run
python3 "$tool" check "$model" "$name" --temporal --arch arm64
```

Use `--run` only with the host architecture. The helper links a shared
library, verifies its `lasso_next` symbol, then loads that same library
and runs Lean's interned Lasso search with the native callback. Pulse
prints two JSON records. The fair property passes with two product states.
The next property fails with a false bit throughout the stem and loop.
Without `--run`, the helper checks the theorem without starting the
search. Use `--elf path` instead to check the routine in an unstripped
application. Review the submitted code before checking or running it.

### Reading the actions theorem

The model-independent theorem `implements_lasso` takes any Veil model
and linked program. The [x86-64 version](../Benchmarks/GenericLace/Assembly/Temporal/ReturnX64.lean)
and [ARM64 version](../Benchmarks/GenericLace/Assembly/Temporal/ReturnArm64.lean)
use the appropriate Kraken ABI. An agent supplies two proofs for a new
model. `implements` relates the word representation to the model's
labelled successors. `provider` proves that every legal call computes the
specified word.

The [generated theorem](../Benchmarks/GenericLace/Assembly/Temporal/templates/Check.lean.in)
for Pulse has the following statement with namespaces shortened.

```lean
theorem linked_correct :
  letI := LassoImage.layout
  let model := Pulse.temporalAssemblyModel
  let actions := decodeActions Submission.pack Submission.unpack Submission.next
  encoding LassoImage.code = some LassoImage.bytes ∧
  (∀ k i, Returns LassoImage.code k i (Submission.next k i)) ∧
  (∀ s, actions s = model.successors s) ∧
  model.checkWith actions = model.check
```

The first two conjuncts identify the linked bytes and require the complete
function to return the specified answer under Kraken's calling convention.
The last two require the same labelled edges and the same result from the
[default Lean search](../Veil/Core/Tools/LivenessMC/LassoInput.lean),
including failed assumptions, property order, per-property counts and the
first counterexample's exact stem and loop. Timing, progress and cancellation
are outside this comparison. The actions and interned workflows support the default
`.interned` route. Omit route options.

Only a full `check` elaborates the theorem and audits its axioms. Use
`--until target`, `--until common` or `--until image` for intermediate
checks. The ISA encoders accept a subset of instructions. The ELF reader,
encoder correspondence to hardware, compiler, loader and FFI remain
trusted. Kraken covers the action routine. The Lasso search runs in Lean.

## Fairness

The checker includes runs that never take an enabled action, so most liveness
properties need fairness assumptions. Without the assumption on `recv`,
`electsLeader` is violated by a run that keeps sending.

## Reading the Result

| Output | Meaning |
| --- | --- |
| `✅ No liveness violation (checked N properties, explored M product states)` | Every run satisfies the N properties. M counts the states of the search's product of the system and the properties, not the system's states |
| `❌ Violation: liveness_failure (violates: p)` | A run violating `p`: a stem from an initial state, followed by a loop that repeats forever |
| `❌ Violation: assumption_failure (violates: a)` | The theory violates assumption `a`; nothing was explored |

The run is also shown in the trace widget.

## Keeping Checks Small and Fast

- The advice of the [Model Checker Guide](ModelChecker-Guide.md#keeping-searches-small-and-fast)
  applies.
- Fairness assumptions quantified over all arguments of an action grow with the
  instance: `∀ s, ∀ n, ∀ next, 𝒲ℱ (recv s n next)` is 27 assumptions for
  `Fin 3`. Assume fairness only for the actions that the property needs.
