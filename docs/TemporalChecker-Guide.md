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

## Checking Lasso's assembly implementation

The [linked Lasso proof](../Veil/Core/Tools/LivenessMC/Assembly/Interned/README.md)
compares x86-64 and ARM64 execution directly with `checkFairInterned`.
It covers both fairness routes, the exploration count on success, and
the exact stem and loop on failure. The [model interface](../Veil/Core/Tools/LivenessMC/Assembly/Interned/Outer/README.md)
describes the required callbacks, data layout and storage bounds.
Use the linked proof driver to check these theorems. The assembly
command below currently uses a separate SCC checker.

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
experimental assembly SCC checker** with Veil's model and temporal product compiled
through Lean's C backend. As for compiled checks, start your Lean file
with `module` and `public import Veil`. The checker interns vertices as
it encounters them and evaluates rows on demand. It handles multiple
roots, fairness and deadlock stuttering. Products with more than four
acceptance sets track the next required mark in the vertex.

The command generates `assembly/<qualified declaration>-product/`.
Give its `AGENT.md` to an agent to implement the model, property atoms
and acceptance marks as an optimized assembly plug-in. The generated
`Check.lean` in each architecture directory fixes the theorem for the
selected properties. The commands printed by Lean verify this workspace
with `--product`. Re-elaboration preserves edits. Use
`set_option veil.assembly.workspaceDir "my-tasks"` to change the directory
or `""` to suppress file generation.

Start with [the assembly and proof map](../Veil/Core/Tools/LivenessMC/Assembly/README.md) to review the implementation.
The default run trusts the [C bridge, compiled model and host recovery](../Veil/Core/Tools/ModelChecker/Concrete/Assembly/Compiled/README.md).
It skips the independent certificate pass and needs no agent or Kraken
installation. `set_option veil.assembly.proofOnly true` generates the
workspace without executing the checker. The proof tools disable execution
and generation during model elaboration. The native adapter supports
16,777,215 product IDs. The proof workspace currently supports 4,095
product IDs and up to four acceptance sets.

### Verifying a model plug-in

The model routine computes one product edge at a time. Its Lean proof
relates the initial keys, transitions and acceptance marks to the
[product of Veil and the negated property](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/ProductPlugin.lean).
The generated [theorem](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/templates/Check.lean.in)
links the entire function to its ELF bytes. It proves that for every
selected property the function returns and the decoded answer satisfies
the [same predicate as Lean Lasso](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/TemporalResult.lean).
A pass establishes the property on every run. A failure supplies a real
violating run at every index of the reported stem and repeating loop.

The proof workspace uses a FIFO that tracks candidate cycle starts
and outstanding marks. The finite key space bounds the search and
makes it possible to prove termination. Tracking pairs of vertices
can require quadratic space. For a worked example,
[Rotor](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Example/Rotor.lean)
starts with either value of `ready` and alternates the phase. It reaches
a high phase but can keep cycling with `ready` false. This example uses
the simpler interface for state eventualities. Run
`python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/test.py` to check both
architectures.

The default native run uses a separate linear-space Tarjan implementation.
Its [experimental proof workflow](../Veil/Core/Tools/LivenessMC/Assembly/SCC/README.md)
uses the same plug-in interface with `--scc`. The Tarjan theorem applies
to completed executions with an accepted rank certificate or witness.
It does not establish termination or acceptance for every input.
For small instances, `--run --prove-run N` proves both facts for the
requested properties with N slots, including the reserved zero slot.

Run the proof tools on Linux with Python 3.10+, Git, Clang and LLD.
Only run Lean and assembly submissions you trust. Use `--run` on the host
architecture or `--elf path` for an existing unstripped executable.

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
