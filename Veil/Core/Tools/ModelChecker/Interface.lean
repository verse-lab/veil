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

inductive ViolationKind where
  | assumptionFailure (violates : List Name)
  | safetyFailure (violates : List Name)
  | deadlock
  /-- An assertion (require/assert) in the code failed during execution. -/
  | assertionFailure (exceptionId : Int)
deriving Inhabited, Hashable, BEq, Repr

instance : ToJson ViolationKind where
  toJson
    | .assumptionFailure violates => Json.mkObj [("kind", "assumption_failure"), ("violates", toJson violates)]
    | .safetyFailure violates => Json.mkObj [("kind", "safety_failure"), ("violates", toJson violates)]
    | .deadlock => Json.mkObj [("kind", "deadlock")]
    | .assertionFailure exId => Json.mkObj [("kind", "assertion_failure"), ("exception_id", toJson exId)]

/-- A condition under which the state exploration should be terminated early,
i.e. before full state space is explored. -/
inductive EarlyTerminationReason (σₕ : Type) where
  | foundViolatingState (fp : σₕ) (violates : List Name)
  | deadlockOccurred (fp : σₕ)
  | assertionFailed (fp : σₕ) (exceptionId : Int)
  | reachedDepthBound (depth : Nat)
  | cancelled
deriving Inhabited, Hashable, BEq, Repr

instance [ToJson σₕ] : ToJson (EarlyTerminationReason σₕ) where
  toJson
    | .foundViolatingState fp violates => Json.mkObj [("kind", "found_violating_state"), ("state_fingerprint", toJson fp), ("violates", toJson violates)]
    | .deadlockOccurred fp => Json.mkObj [("kind", "deadlock_occurred"), ("state_fingerprint", toJson fp)]
    | .assertionFailed fp exId => Json.mkObj [("kind", "assertion_failed"), ("state_fingerprint", toJson fp), ("exception_id", toJson exId)]
    | .reachedDepthBound depth => Json.mkObj [("kind", "reached_depth_bound"), ("depth", toJson depth)]
    | .cancelled => Json.mkObj [("kind", "cancelled")]

inductive TerminationReason (σₕ : Type) where
  | exploredAllReachableStates
  | earlyTermination (condition : EarlyTerminationReason σₕ)
deriving Inhabited, Hashable, BEq, Repr

instance [ToJson σₕ] : ToJson (TerminationReason σₕ) where
  toJson
    | .exploredAllReachableStates => Json.mkObj [("kind", "explored_all_reachable_states")]
    | .earlyTermination condition => Json.mkObj [("kind", "early_termination"), ("condition", toJson condition)]

/-- The result of a command, as its JSON gives it. -/
inductive ModelCheckingResult (σₕ : Type) where
  /-- A violation, with the JSON of the trace that leads to it, if any. -/
  | foundViolation (fp : σₕ) (violation : ViolationKind) (viaTrace : Option Json)
  | noViolationFound (exploredStates : Nat) (terminationReason : TerminationReason σₕ)
  | cancelled
deriving Inhabited

instance [ToJson σₕ] : ToJson (ModelCheckingResult σₕ) where
  toJson
    | .foundViolation fp violation trace => Json.mkObj
        [ ("result", "found_violation"),
          ("violation", toJson violation),
          ("trace", toJson trace),
          ("state_fingerprint", toJson fp) ]
    | .noViolationFound exploredStates reason => Json.mkObj
        [ ("result", "no_violation_found"),
          ("explored_states", toJson exploredStates),
          ("termination_reason", toJson reason) ]
    | .cancelled => Json.mkObj [("result", "cancelled")]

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

-- class ModelChecker (ts : TransitionSystem ρ σ l) where
--   isReachable : SearchParameters ρ σ → Option ParallelConfig → ModelCheckingResult ρ σ l σₕ

end Veil.ModelChecker
