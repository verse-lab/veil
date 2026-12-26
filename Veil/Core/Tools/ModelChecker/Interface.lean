module

public import Veil.Core.Tools.ModelChecker.TransitionSystem
public import Lean.Data.Json

@[expose] public section

namespace Veil.ModelChecker
open Lean


structure SafetyProperty (ρ σ : Type) where
  name : Name := Name.anonymous
  property : ρ → σ → Prop
  [decidable : ∀ th st, Decidable (property th st)]

@[inline, specialize]
def SafetyProperty.holdsOn (p : SafetyProperty ρ σ) (th : ρ) (st : σ) : Bool :=
  @decide (p.property th st) (p.decidable th st)

instance : Inhabited (SafetyProperty ρ σ) where
  default := {
    name := Name.anonymous
    property := fun _ _ => True
  }

structure TheoryProperty (ρ : Type) where
  name : Name := Name.anonymous
  property : ρ → Prop
  [decidable : ∀ th, Decidable (property th)]

@[inline, specialize]
def TheoryProperty.holdsOn (p : TheoryProperty ρ) (th : ρ) : Bool :=
  @decide (p.property th) (p.decidable th)

/-- The JSON of a result that reports `violation`, itself given as JSON. `ModelCheckingResult` in
`widget/src/traceDisplay.tsx` is the type of the results of all commands, as the widget reads them. -/
def foundViolationJson (violation : Json) (trace stateFingerprint : Json := .null) : Json :=
  Json.mkObj
    [ ("result", "found_violation"),
      ("violation", violation),
      ("trace", trace),
      ("state_fingerprint", stateFingerprint) ]

/-- The JSON of a violation: the theory does not satisfy the assumptions `violates`. -/
def assumptionFailureJson (violates : List Name) : Json :=
  Json.mkObj [("kind", "assumption_failure"), ("violates", toJson violates)]

structure SearchParameters (ρ σ : Type) where
  /-- Assumptions that the concrete theory supplied to the model checker must
  satisfy before any state exploration is meaningful. -/
  assumptions : List (TheoryProperty ρ) := []

  /-- Which properties are we trying to find a violation of? (Typically, this
  list contains all the safety properties and invariants of the system.) -/
  invariants : List (SafetyProperty ρ σ)

  /- If a state has no successor states, `terminating` must hold, otherwise a
  deadlock has occurred. -/
  terminating : SafetyProperty ρ σ := default

  /-- State constraints filter out states during model checking. A state is
  explored only if ALL constraints hold on it. States violating any constraint
  are silently skipped (not flagged as violations). -/
  stateConstraints : List (SafetyProperty ρ σ) := []

/-- Check if a state satisfies all state constraints. -/
def SearchParameters.satisfiesConstraints (params : SearchParameters ρ σ) (th : ρ) (st : σ) : Bool :=
  params.stateConstraints.all fun c => c.holdsOn th st

/-- Return the assumptions violated by the concrete theory. -/
def SearchParameters.violatedAssumptions (params : SearchParameters ρ σ) (th : ρ) : List Name :=
  params.assumptions.filterMap fun p =>
    if p.holdsOn th then none else some p.name

/-- Create a filtered transition system that explores only states satisfying
state constraints. -/
@[inline]
def restrictSystemByStateConstraints {ρ σ κ : Type} {th₀ : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th₀)
  (params : SearchParameters ρ σ) (th : ρ) :
  EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th₀ :=
  if params.stateConstraints.isEmpty then sys else {
    initStates := sys.initStates.filter (params.satisfiesConstraints th)
    tr := fun th' st =>
      let ts := sys.tr th' st
      { successes := ts.successes.filter fun (_, st') => params.satisfiesConstraints th st',
        -- Assertion failures should satisfy constraints to be considered.
        failures := ts.failures.filter fun f => params.satisfiesConstraints th f.state }
  }

@[inline]
def violatedInvariantNames {ρ σ : Type}
  (params : SearchParameters ρ σ) (th : ρ) (st : σ) : List Lean.Name :=
  params.invariants.filterMap fun p =>
    if !p.holdsOn th st then some p.name else none

end Veil.ModelChecker
