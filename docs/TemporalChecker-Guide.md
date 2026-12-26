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
The assembly command uses the same search and witness routines. The proof
driver checks the linked checker under that interface. The default run
trusts the compiled model and adapter to meet it.

## Generating an assembly proof task

After `#gen_spec`, use `assembly` in the same position as `interpreted`
or `compiled`. Put any property selection before it.

```lean
#temporal_check assembly { node := Fin 3 }
#temporal_check [electsLeader] assembly { node := Fin 4 } as fourNodes
```

The experimental command captures the concrete theory, constrained model
and selected property formulas. Without `as` it defines
`temporalAssemblyModel` in the current namespace. As for compiled
checks, start your Lean file with `module` and `public import Veil`.

**The default runs Lasso's interned search in x86-64 or ARM64 assembly.**
Veil compiles actions and property evaluation through Lean's C backend.
It applies state constraints, preserves the order of the initial states
and expands successors on demand. The formula determines which of
Lasso's two algorithms runs. The first uses Streett DFS and rechecks
candidate components under tighter fairness constraints. The second
checks feasibility and searches the product with Dijkstra's DFS.
Both use assembly to reconstruct a counterexample. Veil projects the
result back to the original model states.

The [compiled adapter](../Veil/Core/Tools/LivenessMC/Assembly/Interned/Compiled/README.md)
grows storage during exploration. Each expansion sends the search one
packed row of successors. On the Streett route, each successor
identifies both a model state and a state of the property automaton.
The search uses those two numbers directly, so the model need not assign
another ID to each pair. The crossing route still assigns IDs to its
latched states. Each search can use up to 63 marks,
including the latch mark where applicable. The Streett route can use
up to 64 bits in total for fairness options and their marks. Exceeding
a mask limit raises an error. The default run needs Python 3.10 or later and the usual
Veil toolchain. It needs no agent or Kraken installation. Its compiled model, memory management, callbacks and
result conversion are outside the assembly proof.

The command generates `assembly/<qualified declaration>-interned/`.
Give its `AGENT.md` to an agent to implement the model, property atoms
and acceptance marks in assembly. Each architecture gets a
[fixed theorem](../Veil/Core/Tools/LivenessMC/Assembly/Interned/Compiled/Target.lean.in)
in `Check.lean` and two editable files, `Actions.s` and `Proof.lean`.
The theorem requires the same program for every selected property.
Re-elaboration preserves edits. Older `-product` directories stay untouched.
Use `set_option veil.assembly.workspaceDir "my-tasks"` to change the directory
or `""` to suppress file generation.

Use `set_option veil.assembly.proofOnly true` to generate the workspace
without running the checker. The proof tools disable execution and
generation during model elaboration.

### Verifying a model plug-in

For the interned checker, follow the [model interface](../Veil/Core/Tools/LivenessMC/Assembly/Interned/Outer/README.md).
The proof must cover the code that supplies the initial states, expands
the requested rows and transfers control between assembly routines.

Build the generic proofs once with
[`Linked/check.py`](../Veil/Core/Tools/LivenessMC/Assembly/Interned/Linked/check.py)
and set `LASSO_BUILD` to its printed build directory. Use the commands
in the generated `AGENT.md` for the intended architecture. With
`--until target` they check the theorem for your Veil declaration.
With `--until image` they also link the model after the checker and
extract its bytes. The full command checks the model proof, the
encoding of the combined program and the axioms used. A successful
model proof is separate from the default compiled execution.

### Other experimental search algorithms

The separate `--product` workflow uses a FIFO with an accepting-cycle
monitor. Its packed format supports 4,095 product IDs and four acceptance
sets. These bounds apply only to this workflow.
The model routine computes one product edge at a time. Its Lean proof
relates the initial keys, transitions and acceptance marks to the
[product of Veil and the negated property](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/ProductPlugin.lean).
The generated [theorem](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Packed/templates/Check.lean.in)
links the entire function to its ELF bytes. It proves that for every
selected property the function returns and the decoded answer satisfies
the [same predicate as Lean Lasso](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/TemporalResult.lean).
A pass establishes the property on every run. A failure supplies a real
violating run at every index of the reported stem and repeating loop.

The FIFO tracks candidate cycle starts and outstanding marks.
The finite key space bounds the search and
makes it possible to prove termination. Tracking pairs of vertices
can require quadratic space. For a worked example,
[Rotor](../Veil/Core/Tools/LivenessMC/Assembly/Cycle/Example/Rotor.lean)
starts with either value of `ready` and alternates the phase. It reaches
a high phase but can keep cycling with `ready` false. This example uses
the simpler interface for state eventualities. Run
`python3 Veil/Core/Tools/LivenessMC/Assembly/Cycle/test.py` to check both
architectures.

An [experimental Tarjan search](../Veil/Core/Tools/LivenessMC/Assembly/SCC/README.md)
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
