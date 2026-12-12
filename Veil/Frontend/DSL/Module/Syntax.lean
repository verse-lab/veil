module


public meta import Lean
public meta import Lean.Parser
public meta import Lentil.Basic

public meta section

open Lean Lean.Parser


namespace Veil

section VeilKeywords

/- FIXME: Veil keywords introduce a reserved symbol, which means users of Veil
can't use them in their code.

See
[Naming conflict when defining a new syntax](https://leanprover.zulipchat.com/#narrow/channel/270676-lean4/topic/.E2.9C.94.20Naming.20conflict.20when.20defining.20a.20new.20syntax)
thread on Zulip for more details, particularly
[this comment](https://leanprover.zulipchat.com/#narrow/channel/270676-lean4/topic/.E2.9C.94.20Naming.20conflict.20when.20defining.20a.20new.20syntax/near/502658016).
Unfortunately, this means all our keywords (`veil`, `module,` `type`, etc.) are
reserved symbols, so users of Veil can't use them in their code. -/


declare_syntax_cat veilKeyword
syntax (name := kw_veil) "veil" : veilKeyword
syntax (name := kw_module) "module" : veilKeyword

scoped syntax (name := kw_type) "type" : veilKeyword
scoped syntax (name := kw_enum) "enum" : veilKeyword
scoped syntax (name := kw_param) "param" : veilKeyword
scoped syntax (name := kw_instantiate) "instantiate" : veilKeyword

scoped syntax (name := kw_immutable) "immutable" : veilKeyword
scoped syntax (name := kw_mutable) "mutable" : veilKeyword

scoped syntax (name := kw_individual) "individual" : veilKeyword
scoped syntax (name := kw_relation) "relation" : veilKeyword
scoped syntax (name := kw_function) "function" : veilKeyword

scoped syntax (name := kw_theory) "theory" : veilKeyword
scoped syntax (name := kw_ghost) "ghost" : veilKeyword

scoped syntax (name := kw_includes) "includes" : veilKeyword

scoped syntax (name := kw_as) "as" : veilKeyword

scoped syntax (name := kw_gen_state) "#gen_state" : veilKeyword

scoped syntax (name := kw_after_init) "after_init" : veilKeyword

scoped syntax (name := kw_transition) "transition" : veilKeyword
scoped syntax (name := kw_action) "action" : veilKeyword
scoped syntax (name := kw_procedure) "procedure" : veilKeyword

scoped syntax (name := kw_open_isolate) "open_isolate" : veilKeyword
scoped syntax (name := kw_close_isolate) "close_isolate" : veilKeyword

scoped syntax (name := kw_trusted) "trusted" : veilKeyword

scoped syntax (name := kw_assumption) "assumption" : veilKeyword
scoped syntax (name := kw_invariant) "invariant" : veilKeyword
scoped syntax (name := kw_safety) "safety" : veilKeyword
scoped syntax (name := kw_termination) "termination" : veilKeyword
scoped syntax (name := kw_state_constraint) "state_constraint" : veilKeyword

scoped syntax (name := kw_gen_spec) "#gen_spec" : veilKeyword
scoped syntax (name := kw_gen_executable) "#gen_executable" : veilKeyword
scoped syntax (name := kw_gen_theorems) "#gen_theorems" : veilKeyword

scoped syntax (name := kw_temporal) "temporal" : veilKeyword
scoped syntax (name := kw_prove_temporal_by) "prove_temporal_by" : veilKeyword

/-- Resolve a Veil module declaration by name, inserting hidden module parameters
and an ambient theory argument when appropriate. -/
scoped syntax (name := kw_veil_term) "veil_term% " ident : term

/-- Shorthand for the transition view of a Veil action: `veil_tr% act` expands
to `veil_term% act.ext.tr`. -/
scoped syntax (name := kw_veil_tr) "veil_tr% " ident : term

scoped syntax (name := kw_fetch_temporal_theorem_body) "temporal_theorem_body_of% " ident : term

end VeilKeywords

/-!
  # Specification Language Syntax

  This file defines the syntax for the specification language, which is used to
  declare Veil modules.

-/
/-- Declare a Veil module.

Example:
```lean
veil module MyModule
  [module goes here]
end MyModule
```
-/
syntax (name := moduleDeclaration) atomic(kw_veil kw_module) ident : command


/-- Declare an uninterpreted type.

Example:
```lean
type node
```
-/
scoped syntax (name := typeDeclaration) kw_type ident : command

/--Declare an enum type.

Example:
```lean
enum switch_state = {on, off}
```
-/
scoped syntax (name := enumDeclaration) kw_enum ident "=" "{" ident,+ "}" : command

/-- Instantiate a typeclass instance.

Example:
```lean
instantiate tot : TotalOrder node
```
-/
scoped syntax (name := instanceDeclaration) kw_instantiate ident " : " term : command

/-- Declare an uninterpreted parameter of arbitrary type.
`type` is a special case of `param` (equivalent to `param name : Type`
plus auto-generated `DecidableEq` and `Inhabited` instances).
Dependencies between `param`s are allowed.

`param` is superficially similar to `immutable individual`, since both
introduce named *values*. However, there are important structural differences:

- **Structural role**: `param` values are universal parameters of `State`,
  `Theory`, and `Label` (like `type`). In contrast, `immutable` values are
  fields of the `Theory` structure.
- **Type dependency**: State components (mutable and immutable) can depend on
  `param`s in their types (e.g., `function f : node → Fin n` when
  `param n : Nat`). State component types cannot depend on `immutable` values.
- **Instantiation vs Theory**: `param` values are provided in the
  `Instantiation` structure (first argument of `#model_check`). `immutable`
  values are provided in the `Theory` term (second argument).
- **No auto-instances**: Unlike `type`, `param` does **NOT** auto-generate
  `DecidableEq` or `Inhabited` instances. In other words, `type` is `param name : Type`
  plus some instance declarations.

Example:
```lean
param n : Nat
param m : Fin n   -- dependent parameters allowed
```
-/
scoped syntax (name := parameterDeclaration) kw_param ident " : " term : command

/- ## State -/
declare_syntax_cat stateMutability

/-- This state component cannot be modified. If you have `immutable` state, you
typically want to make `assumption`s about it. -/
scoped syntax (name := immutableState) kw_immutable : stateMutability
/-- This state component can be modified. This is the default. -/
scoped syntax (name := mutableState) kw_mutable : stateMutability

declare_syntax_cat stateComponentKind

/-- A state component that is an individual value, e.g.
`individual currentRound : round`
-/
scoped syntax (name := individualStateComponent) kw_individual : stateComponentKind
/-- A state component that is a relation, e.g.
`relation initial_msg : address → address → round → value → Prop`

Relations can also be defined with names for the arguments, e.g.
`relation sent (n : address) (r : round)`
-/
scoped syntax (name := relationStateComponent) kw_relation : stateComponentKind

/-- A state component that is a function, e.g.
`function currentRound : address → round`

Functions can also be defined with names for the arguments, e.g.
`function currentRound (n : address) : round`
-/
scoped syntax (name := functionStateComponent) kw_function : stateComponentKind

/-- This state component is the state of another module. -/
scoped syntax (name := moduleStateComponent) kw_module : stateComponentKind

/-- Assemble the state type for this Veil module, based on the previously
declared state components. -/
scoped syntax (name := genState) "#gen_state" : command

/-- Declares a state component using the `[mut] [kind] name (args) : type` syntax. -/
scoped syntax (name := stateComponentDeclaration) (stateMutability)? stateComponentKind ident bracketedBinder* (":" term)? : command

/-- A module abbreviation, e.g. `as rb`. -/
syntax moduleAbbrev := (kw_as ident)

/-- Declare a dependency on another module. -/
scoped syntax (name := declareDependency) kw_includes ident term:max* moduleAbbrev : command

/- ## Ghost definitions -/

/-- Define a ghost relation. By default, `ghost relation`s depend on both the
background theory and the state. If you want to define a ghost relation that
only depends on the background theory, define a `theory ghost relation`. Example:

  ```lean
  ghost relation R (r : round) (v : value) := [definition]
  theory ghost relation V (v : value) := [definition]
  ```
-/
scoped syntax (name := ghostRelationDefinition) kw_theory ? kw_ghost kw_relation ident explicitBinders ? ":=" term : command

/-- Define a ghost function. Ghost functions are like ghost relations but can
return any type (not just `Prop`). An optional return type annotation is
supported. By default, ghost functions depend on both the background theory
and the state. Use `theory ghost function` for functions that depend only on
the background theory. Example:

  ```lean
  ghost function myFn (n : node) : SomeType := body
  ghost function myFn (n : node) := body
  theory ghost function myFn (n : node) : SomeType := body
  ```
-/
scoped syntax (name := ghostFunctionDefinition) kw_theory ? kw_ghost kw_function ident explicitBinders ? (":" term)? ":=" term : command

/- ## Initial state -/

/-- Define the initial state as an imperative program that executes on top of a
non-deterministic initial state. The initial state is given by the post-state
after executing `after_init` starting from the unspecified initial state. -/
scoped syntax (name := initializerDefinition) kw_after_init "{" doSeq "}" : command

/- ## Actions -/

/-- Transition defined via a Veil two-state relation, which implicitly has
access to the state variables. The post-state can be referred to with primed
variable names, e.g. `initial_msg'`.

Every variable that is not mentioned with its primed name is assumed to
be unchanged.

Example:

```lean
transition byz = {
  (∀ (src dst : node) (r : round) (v : value),
    (¬ is_byz src ∧ (initial_msg src dst r v ↔ initial_msg' src dst r v)) ∨
    (is_byz src ∧ (initial_msg src dst r v → initial_msg' src dst r v))) ∧
```
 -/
scoped syntax (name := transitionDefinition) (priority := high) kw_transition ident explicitBinders ? "{" term "}" : command

declare_syntax_cat procedureKind

scoped syntax (name := actionKind) kw_action : procedureKind
scoped syntax (name := procedureKind) kw_procedure : procedureKind

/-- An imperative `procedure` or `action` in Veil. -/
scoped syntax (name := procedureDefinition) procedureKind ident (explicitBinders)? "{" doSeq "}" : command

scoped syntax (name := procedureDefinitionWithSpec) procedureKind ident (explicitBinders)? doSeq "{" doSeq "}" : command

/- ## Assertions -/

declare_syntax_cat propertyName
scoped syntax (name := propertyName) "[" ident "]" : propertyName

scoped syntax (name := openIsolate) kw_open_isolate ident ("with" ident+)? : command
scoped syntax (name := closeIsolate) kw_close_isolate : command

declare_syntax_cat propertyTrustKind

/-- This property is assumed to hold. `assumption`s can only talk about
`immutable` state components, so if you want an 'assumption' about a `mutable`
state component, you must use `trusted invariant`. -/
scoped syntax (name := trustedProperty) kw_trusted : propertyTrustKind

declare_syntax_cat propertyKind

/-- An `assumption` is a background axiom. Assumptions can only refer to
`immutable` state components.

If you want to assume facts about `mutable` state components, use
`trusted invariant`. -/
scoped syntax (name := assumptionKind) kw_assumption : propertyKind

scoped syntax (name := trustedInvariantKind) kw_trusted kw_invariant : propertyKind

/-- An `invariant` is a property that we are asserting holds for all reachable
states of the system. Invariants can refer to both `immutable` and `mutable`
state components. -/
scoped syntax (name := invariantKind) kw_invariant : propertyKind

/-- `safety` is a synonym for `invariant`. As a co-/
scoped syntax (name := safetyKind) kw_safety : propertyKind

/--`termination` is also a synonym for `invariant`, but only used for model checker,
which would not be emitted to VC generator while verification. -/
scoped syntax (name := terminationKind) kw_termination : propertyKind

/-- A `state_constraint` filters out states during model checking.
States that do not satisfy the constraint are not explored. -/
scoped syntax (name := stateConstraintKind) kw_state_constraint : propertyKind

/-- An assertion. -/
scoped syntax (name := assertionDeclaration) propertyKind (propertyName)? term : command

/- ## Temporal (LTL) properties

Formulas are written in Lentil's `tlfml` category; see `temporal` for how Veil reads them. -/

/-- A temporal property is an LTL formula over the system's execution traces. Unlike safety
properties, which are state predicates, temporal properties are properties about traces.

Veil defines it twice: `p`, a `Lentil.pred` that `prove_temporal_by [p]` proves, and `p.ast`, an
`Lasso.Formula` syntax tree that `#temporal_check` checks. `(only := verify)` and `(only := check)` keep
one of them. Without `(only := …)`, a definition that fails to elaborate is dropped with a warning, e.g.
`p.ast` when the formula uses `⟨ r ⟩` for a relation `r` that is not one of the module's actions.

Declared before `#gen_spec`, the definitions are generated once the spec is finalized; declared after,
right away. Inside `⌜ … ⌝`, the module's theory and state fields and its ghosts are in scope, as in an
assertion.

The module's actions appear in `Enabled a`, `⟨ a ⟩`, `𝒲ℱ a` and `𝒮ℱ a`, applied to all, some or none of
their arguments. A parameter left open, as `·` (`a · y`) or by leaving out the trailing arguments (`a x`),
stands for some value of it: `a · y` stands for the action `∃ x, a x y`, and the unapplied `a` for some
instantiation of `a`. `Enabled a` means the same in `p` and `p.ast`: some execution of `a` does not throw.

---

**Caveat.** `⟨ a ⟩` does not:
- in `p`, it is Lentil's action predicate: the transition relation of `a` holds between the two states,
  i.e. the step has the same effect as some execution of `a` from the same starting state;
- in `p.ast`, it holds on a step whose label is (an instantiation of) `a`, i.e. the step the model checker
  took *is* `a`.

If two distinct actions `a` and `b` have the same transition relation, a step taken by `b`
satisfies `⟨ a ⟩` in `p`, but not in `p.ast`. Consequently, the two definitions of a temporal
property can give different answers; see `ParallelEdges` in `VeilTest/ActionAtoms.lean`.

---

`𝒲ℱ a` and `𝒮ℱ a` are weak and strong fairness. For `p.ast` they unfold to `(◇ □ Enabled a) → □ ◇ ⟨ a ⟩`
and `(□ ◇ Enabled a) → □ ◇ ⟨ a ⟩` (Lentil's `wf_as_implies` and `sf_as_implies`). Since an unapplied `a`
stands for some instantiation, `𝒲ℱ a` does not make every instantiation of `a` fair: a run that keeps
taking `a 2` satisfies `𝒲ℱ a`, even if `a 1` can always fire and is never taken. To make every
instantiation of `a` fair, write `∀ x, 𝒲ℱ (a x)`. In between, `∀ y, 𝒲ℱ (a · y)` makes `∃ x, a x y` fair for
every `y`.

The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` can also be an *action formula*. This is a formula that reads only
the current and the next state, such as `up ∨ down`, `⌜ g ⌝ ∧ (send ∨ recv)`, `∃ n, hop n` or
`⟨ up ⟩ ∧ ◯ ⌜ b ⌝`. It stands for a single action, and each action `a` of the module in it is read as `⟨ a ⟩`.
For example, `𝒲ℱ (up ∨ down)` makes the group of `up` and `down` fair. This is weaker than
`𝒲ℱ up ∧ 𝒲ℱ down`: a run that keeps taking `up` satisfies `𝒲ℱ (up ∨ down)`, even if `down` can always fire.
In `p`, the action is `Lentil.action_of_pred` of the formula. `p.ast` reads an action formula built from
actions, `∨`, `∃ x, …`, `∃ x : T, …`, and the guards `⌜ g ⌝ ∧ …` and `⌞ P ⌟ ∧ …` on the left. `Enabled` and
`⟨ … ⟩` distribute over these, so `Enabled (⌜ g ⌝ ∧ (send ∨ recv))` is `⌜ g ⌝ ∧ (Enabled send ∨ Enabled recv)`.
Only `p` reads the other action formulas, such as `⟨ up ⟩ ∧ ◯ ⌜ b ⌝`, so a property that uses one needs
`(only := verify)`.

`∀ x, φ` and `∃ x, φ` (or `∀ x : T, φ` and `∃ x : T, φ`) quantify over all values of the type of `x`.
To model check them, the type needs an `Enumeration` instance: `#temporal_check` checks the conjunction
(for `∀`) or the disjunction (for `∃`) of `φ` over the values that the instance lists. For a sort, this
is the instance of the type that `#temporal_check` puts in for the sort, e.g. `Fin 3`.

Example:
```lean
temporal [someChosen] ◇ ⌜ chosen = 1 ⌝
temporal [sendIsFair] □ (Enabled send → ◇ ⟨ send ⟩)
temporal [allSent] (∀ n, 𝒲ℱ (send n)) → ∀ n, ◇ ⌜ sent n ⌝
temporal [allReceived] (∀ dst, 𝒲ℱ (deliver · dst)) → ∀ dst, □ ◇ ⌜ received dst ⌝
temporal [eventuallyChosen] 𝒲ℱ choose → ◇ ⌜ ∃ v, chosen v ⌝
temporal (only := verify) [eitherClears] 𝒲ℱ (leftClear ∨ rightClear) → ⌜ pending ⌝ ↝ ⌜ ¬ pending ⌝
```
-/
syntax (name := temporalDeclaration)
  kw_temporal (atomic("(" &"only") " := " ident ")")? (propertyName)? tlfml : command

/-- Name a temporal formula of the module, possibly with parameters, so that other formulas can use it.
A temporal lemma then states a long premise only once:
```lean
veil_temporal_def fair (n : node) := 𝒲ℱ (send n · ∨ recv n)

veil_temporal_lemma progress (n : node) :
    (□ ⟨ NextStep ⟩ ∧ fair n) |-tl- (⌜ pending n ⌝ ↝ ⌜ ¬ pending n ⌝)
```
Like `veil_temporal_lemma`, this command must be in the scope of a Veil module, after `#gen_spec`.
The formula reads the module's fields, actions and ghosts as the formula of a `temporal` property does.
It can also use the temporal definitions before it.

Veil defines `fair` as a `Lentil.pred` over the module parameters and a theory `th`. In the formulas of the
module, the name `fair` stands for this definition at the theory `th`, as the name of an action stands for
its transition relation. These formulas are the statements of temporal lemmas, the temporal properties and
temporal definitions declared after `fair`, and the formulas in a proof with `veil.temporal.moduleAtoms`.
So `fair n` takes only the parameters of `fair`. A local variable named `fair` keeps its meaning.
On the left of `|-tl-`, a formula that is `fair n` alone needs parentheses, as in `(fair n) |-tl- …`.

Currently `Enabled`, `⟨ … ⟩`, `𝒲ℱ` and `𝒮ℱ` cannot take `fair n`.

In a proof, `fair n` stays folded. Lentil's rules such as `Lentil.wf1_original'`, `tassumption` and the
premises of `thave_veil_temporal_lemma` match it by definitional equality, so they see through it.
`unveil_temporal` unfolds it. The tactics that take a formula apart, such as `tspecialize`, `trcases` and
`tmonotone`, do not see through it: unfold it first with `tunfold fair at h`.
`#temporal_check` reads `fair n` as its formula. -/
syntax (name := temporalDefinition) "veil_temporal_def " ident explicitBinders ? " := " tlfml : command

/-- Prove a previously declared temporal property `p` using tactics.
Must come after `#gen_spec` since it needs the assembled transition system.
The tactic block should prove that the temporal property holds on all
system behaviors.

The tactics run after `tstart hInit hNext hInv` and `tdsimp only [p]`:
the proof-mode hypotheses `hInit`, `hNext` and `hInv` are the conjuncts
`⌜ Init ⌝`, `□ ⟨ NextStep ⟩` and `□ ⌜ Invariants ⌝` of the behavior, and `p` is
unfolded in the goal.

With `set_option veil.temporal.moduleAtoms true in`, a formula in the proof, as in `thave`,
reads its atoms as the declaration of a temporal property does. `⌜ … ⌝` sees the module's
fields. The name of an action `a` stands for its transition relation at the theory `th`,
`a.ext.tr` applied to the module parameters, and `NextStep` for that of the module. For example,
`thave h : □ (⌜ cnt > 0 ⌝ → Enabled (down ∨ up ·)) by …` states a fact about the actions
`down` and `up`.

`prove_temporal_by [p]` proves the theorem `p._proof`, for every representation `χ` of the
fields and every environment state `σ` that contains the module's state.
`prove_temporal_by (abstract) [p]` proves `p._abstract_proof` instead: the same statement
for the module's abstract state `State (FieldAbstractType …)` alone, where fields are plain
functions. There, actions, `NextStep`, `Init`, `Enabled` and ghosts can simply be unfolded,
so `unveil_temporal` and `veil_solve_temporal` need none of the generated `tr_abstract`
theorems, and a state predicate in the proof can read fields directly
(`fun st => st.f x`). `Decidable` instances that the actions need and that do not exist
for the abstract state are classical. -/
syntax (name := proveTemporalBy)
  kw_prove_temporal_by (atomic("(" &"abstract" ")"))? (propertyName)? tacticSeq : command

/-- Assemble the specification. -/
scoped syntax (name := genSpec) kw_gen_spec : command

/-- Generate executable actions and the enumerable transition system without running a search.
Requires a finalized specification (`#gen_spec`).

Options:
- `borrowArgs` (default `true`): the actions take the theory and the state borrowed (`@&`).
  `#gen_executable -borrowArgs` extracts them owned instead.

`#model_check` and `#simulate` generate these definitions with the default options when the module
does not have them yet, so `#gen_executable` with other options must come before them. -/
scoped syntax (name := genExecutable) kw_gen_executable Parser.Tactic.optConfig : command

/-- Run the current module's verification conditions (VCs) and add Lean theorem
declarations for those with successful proof witnesses.

Requires a finalized specification (`#gen_spec`). If `veil.deferVCGeneration`
is enabled, generate the deferred verification definitions and VCs first.
Starts any pending checks and blocks elaboration until all VCs have completed;
no preceding `#check_invariants` is needed.

Theorems use the VC names in the current namespace, e.g. `keep_excluded` for
action `keep` and invariant `[excluded]`, or `keep_doesNotThrow` for its assertion
check. VCs without a successful proof witness are skipped, including successful
trace queries that do not produce proofs.

Repeated calls to this reuse existing declarations with definitionally equal types;
a name collision with a different type is an error. -/
scoped syntax (name := genTheorems) kw_gen_theorems : command

syntax proofInstEntry := ident " := " term

/-- State the verification conditions on an instantiation of some of the
module's parameters, e.g. a sequence sort fixed to `List`:

```lean
prove_on_instantiation { msgq := List node, pos := Int } smt_sees { pos }
```

Write it after `#gen_state` and before `#gen_spec`. Each VC is then stated with
the given parameters replaced, and instances about them (`DecidableEq`,
`Inhabited`, `instantiate`d classes) found by instance search or given in the
same braces, so a hand proof of a VC sees the instantiated types. SMT still
proves each VC on the module with the parameters abstract, except for those
named in `smt_sees` (default: none) and the instances about them: with
`pos := Int` seen, SMT reasons about `Int` arithmetic; unseen, about an
uninterpreted sort with the class's axioms. Parameters not named stay
universally quantified. -/
scoped syntax (name := proveOnInstantiation) "prove_on_instantiation " "{" sepBy(proofInstEntry, ", ") "}"
  (" smt_sees " "{" ident,* "}")? : command

/-- Set `smt_sees` of `prove_on_instantiation` for the VC of one action
(or `initializer`) and one invariant (or `doesNotThrow`). -/
scoped syntax (name := smtSeesFor) "smt_sees_for " ident ppSpace ident " {" ident,* "}" : command

scoped syntax (name := checkInvariants) "#check_invariants" : command

scoped syntax (name := checkAction) "#check_action" ident : command

/-- Prove an action/invariant VC after automatically running `unveil`.
The VC style is `wp` or `tr`; `doesNotThrow` selects the WP exception VC. -/
scoped syntax (name := proveVeilInvariantGoal)
  "prove_veil_invariant_goal " ident ident " using " (&"wp" <|> &"tr") " by " Tactic.tacticSeqIndentGt : command

/-- Run the explicit state model checker on the current module with the given
type instantiation and theory. The optional `maxDepth` parameter limits how
deep the breadth-first search will go before terminating.

## Execution Modes

**Default behavior** (`#model_check`):
- Runs interpreted mode immediately and shows real-time progress
- Starts compilation in background
- When compilation finishes (if no violation found yet), automatically restarts
  with the compiled binary for faster execution

**Interpreted-only mode** (`#model_check interpreted`):
- Runs only interpreted mode without background compilation
- Use this when you don't need the compiled binary

Example:
```lean
#model_check { node := Fin 5 } {baaaa := fun _ _ => 0}
#model_check { node := Fin 5 } {baaaa := fun _ _ => 0} (maxDepth := 10)
#model_check { node := Fin 5 }  -- theory term can be omitted if there are no theory fields
#model_check interpreted { node := Fin 5 } {}  -- interpreted only, no compilation
#model_check { node := Fin 5 } {} (fingerprintType := UInt64)  -- 64-bit fingerprints
#model_check { node := Fin 5 } {} (seenSet := HAMTMapShard)  -- faster parallel search, more memory
```

This will check all invariants and terminate early if a violation is found or
the maximum depth is reached.

`fingerprintType` picks the type of the state fingerprints that the checker
stores (default `Nat`: the state's hash cut to 63 bits, `StateFingerprint.ofHashNat`).
Any type works that has a `StateFingerprint` instance for the state, `Repr`,
`Inhabited` and `ToJson` instances, and what the seen set needs (see `seenSet`).
`UInt64` keeps the full hash, but the checker stores each one as a separate heap
object, so it uses more memory.

`seenSet` picks the map type of the shards of the parallel search's seen set,
which also records how the search first reached each state, to recover
counterexample traces. It is a function of the fingerprint type, then of the type
of the records: the checker uses `seenSet σₕ (LogEntry σₕ κ)` for fingerprints of
type `σₕ` and labels of type `κ`, which needs a `MapShard` instance. Choose it by
how much memory the search can spare:
* `TreeMapShard` (the default), a `Std.TreeMap`, usually takes the least memory. It needs
  a lawful `Ord` on fingerprints (`Std.TransOrd`, `Std.LawfulBEqOrd`).
* `HAMTMapShard`, a verified HAMT, makes the parallel search faster but takes more
  memory per state. Use it when the states fit in memory with room to spare: close
  to the limit, the system compresses or pages out the checker's memory, and the
  search becomes slower than with the default.

The sequential search does not use this set.

As with the other options, write the theory term (`{}` if empty) before these
options, or the first one is parsed as the theory.

## Important: the model checker is not complete!

In its current implementation, the model checker DOES NOT enumerate all
possible theories and all possible instantiations of the type classes used. It
only uses the theory you explicitly provide and the default instances for the
type classes.

This means that it should only be used for testing. In the future, we will add
support for complete enumeration of background theories.
-/
declare_syntax_cat modelCheckMode
scoped syntax (name := interpreted) "interpreted" : modelCheckMode
scoped syntax (name := compiled) "compiled" : modelCheckMode

/-- Optional clause supplying a proof tactic for an additional static proof that
the provided theory satisfies the module's assumptions. `#model_check` always
evaluates assumptions at runtime before state exploration; this clause can be
used when a separate elaboration-time proof is desired. `Assumptions` is
automatically unfolded via `dsimp` first; if no tactic is given,
`first | decide | native_decide` is used. -/
syntax assumptionsHoldBy := "assumptions_hold_by " tacticSeq

scoped syntax (name := modelCheck) "#model_check " (modelCheckMode)? term:max (term:max)? Parser.Tactic.optConfig (assumptionsHoldBy)? : command

/-- Build the model checker that `#model_check compiled` would run for module `X` with the given
instantiation, theory and options, *without running it*. Use it outside module `X`, typically in a
file importing the one that declares it: there `X` needs `#gen_executable` (or a `#model_check`,
which generates the executable definitions too).

```lean
#mc_config Paxos { acceptor := Fin 3, value := Fin 2, MsgSet := OrdList _ } {} (maxDepth := 10)
```

The instantiation and the theory are elaborated as by `#model_check` inside the module, and its
holes are filled likewise. The theory can be left out, for `{}`, even when options follow. The
options are those of `#model_check`, except `sequential` and `parallelCfg`, also within `config`:
the binary takes the parallel configuration as arguments. Like the instantiation and the theory,
the values of the options can use the names of the module's namespace.

The build is the one of `#model_check compiled`, in the background: it uses the same build folders
in `.lake/model_checker_builds`, which are reused and cleaned up as for `#model_check`
(`veil.modelChecker.maxStoredBuilds`). Once built, the binary is copied to `.lake/model_checkers`
and reported as `Model checker built: <path>`. The copy is only a mirror of the binary that the
cleanup of build folders leaves alone, so that it can be run later; it is never used for building.
The `veil.modelChecker.maxStoredCheckers` most recent copies are kept. -/
-- `atomic` lets options follow a left-out theory, instead of being parsed as one
syntax (name := modelCheckBuild) "#mc_config " ident ppSpace term:max (ppSpace atomic(term:max))? Parser.Tactic.optConfig : command

/-- Proves the `FiniteReach` certificate of `(route := .ndfs)`. -/
syntax finiteReachBy := "finite_reach_by " tacticSeq

/-- Check all declared `temporal` properties that are model checked (not `only := verify`) on the
instantiated system.
Requires `#gen_spec`; executable definitions are generated automatically. Like `#model_check`,
the default runs interpreted while compiling in the background and switches to the native
binary if the interpreted search has not finished. Already passed properties are skipped;
the first unfinished property restarts its search. `interpreted` and `compiled` select one
mode only. Compiled execution requires a `module` header and `public import Veil`.

Assumptions are evaluated at runtime; `assumptions_hold_by` optionally proves them statically.
State constraints restrict the graph. There is no depth bound: checking finite reachable
systems is exhaustive. Deadlocks are implicitly extended with stuttering steps;
use `#model_check` to check safety invariants, assertion failures, and deadlocks separately.
Violations display the state projections of a counterexample stem and repeating loop.

Properties named in brackets are checked alone, in declaration order.

`route` selects the search (`Veil.LivenessMC.Route`); the default is `interned`. `ndfs` also needs
`finite_reach_by`. As with `#model_check`, write the theory term (`{}` if empty) before the option.

```
#temporal_check [goal] { node := Fin 3 } {}
#temporal_check [goal] [noFair] compiled { node := Fin 3 } {}
#temporal_check interpreted { node := Fin 3 } {}
#temporal_check compiled { node := Fin 3 } {}
#temporal_check { node := Fin 3 } {}
#temporal_check compiled { node := Fin 3 } {} (route := .prune)
#temporal_check compiled { node := Fin 3 } {} (route := .ndfs) finite_reach_by native_decide
```
-/
scoped syntax (name := livenessCheck) "#temporal_check " (propertyName)* (modelCheckMode)? term:max (term:max)? Parser.Tactic.optConfig (finiteReachBy)? (assumptionsHoldBy)? : command

/-- Execute a concrete Veil action/procedure term using the same nondeterministic
extraction machinery as `#model_check`, and print every possible return value
and final state. Intended for internal regression tests. -/
scoped syntax (name := veilExecAction) "#__veil_exec_action " term:max term:max term:max term:max : command

/-- Term form of `#__veil_exec_action`, intended for assertions in regression
tests. -/
scoped syntax (name := veilExecActionTerm) "__veil_exec_action% " term:max term:max term:max term:max : term

/-- Configure the concrete runtime representation for `relation` or `function` fields.
This command must be used before `#gen_state`.

Example:
```lean
veil_set_field_representation relation Std.ExtTreeSet
veil_set_field_representation function Std.ExtTreeMap
```
-/
declare_syntax_cat concreteRepField
scoped syntax (name := crRelation) kw_relation : concreteRepField
scoped syntax (name := crFunction) kw_function : concreteRepField

scoped syntax (name := concreteRepresentationDecl) "veil_set_field_representation " concreteRepField ident : command

/-- Run random-walk simulation on the current module. Provide the type
instantiation and theory, optionally followed by the settings:

```lean
#simulate { node := Fin 3 } {} (numTraces := 2000) (maxSteps := 500) (seed := 42)
```

Each trace starts from a randomly selected initial state and follows random
successor outcomes. Simulation reports invariant violations, assertion failures,
and deadlocks, stopping at the first violation. Finding no violation in the
sampled traces does not prove correctness.

The progress display includes a histogram of the depths reached.

## Settings

- `numTraces` (default `10000`): number of random traces to attempt.
- `maxSteps` (default `100`): maximum number of action transitions per trace.
  Traces can end before reaching the bound.
- `seed` (default `0`): a nonzero seed controls the random choices for replay.
  If omitted or 0, a random seed is generated. The seed is shown in the output;
  reuse it with the same specification, instantiation, and settings to replay.

Defaults can be changed with `set_option veil.simulate.numTraces ...` and
`set_option veil.simulate.maxSteps ...`; explicit command settings override
them.

## Execution Modes

**Default behavior** (`#simulate`):
- Runs interpreted mode immediately and shows streaming progress
- Starts compilation in background
- When compilation finishes before interpreted mode does, restarts with the
  compiled binary using the same chosen seed

**Interpreted-only mode** (`#simulate interpreted`):
- Runs only interpreted mode without background compilation

**Compiled-only mode** (`#simulate compiled`):
- Builds and runs the compiled binary directly

For a module without abstract types or immutable fields:
```lean
#simulate {} {} (numTraces := 2000) (maxSteps := 500) (seed := 42)
#simulate compiled {} {} (numTraces := 100) (maxSteps := 1000) (seed := 42)
```
-/
scoped syntax (name := simulate) "#simulate " (modelCheckMode)? term:max (term:max)? Parser.Tactic.optConfig (assumptionsHoldBy)? : command

end Veil
