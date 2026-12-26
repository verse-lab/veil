module

public import Lace.Core.Trace
public import Veil.Core.Tools.ModelChecker.Interface

@[expose] public section

/-! # A Veil module as a system of `Lace`

`#model_check` searches `toLace`. `#simulate` walks through the module's own transition system, but
reports the same violations (`StateViolation`), with a trace that is valid in `toLace`. -/

namespace Veil.ModelChecker

/-- What can be wrong with a state. This has no failed assumptions, which are about the theory. An
assertion failure comes with the transition that fails. -/
inductive StateViolation (κ σ : Type) where
  | safetyFailure (violates : List Lean.Name)
  | assertionFailure (failed : FailedTransition κ Int σ)
  | deadlock

open Lean in
instance {κ σ : Type} : ToJson (StateViolation κ σ) where
  toJson
    | .safetyFailure violates => Json.mkObj [("kind", "safety_failure"), ("violates", toJson violates)]
    | .assertionFailure failed => Json.mkObj [("kind", "assertion_failure"), ("exception_id", toJson failed.error)]
    | .deadlock => Json.mkObj [("kind", "deadlock")]

section

variable {ρ σ κ : Type} {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (params : SearchParameters ρ σ)

omit th in
/-- What is wrong with the state `s`, whose transitions are `ts`. The search reports the first
violation in the list. -/
def violationsOf (th : ρ) (s : σ) (ts : Transitions κ Int σ) : List (StateViolation κ σ) :=
  let names := violatedInvariantNames params th s
  (if names.isEmpty then [] else [.safetyFailure names]) ++
    ts.failures.map .assertionFailure ++
    (if ts.successes.isEmpty && !params.terminating.holdsOn th s then [.deadlock] else [])

/-- `sys` as a system of `Lace`, with the violations of `params`. The state constraints of `params`
are not applied here: `sys` is already restricted to them (`restrictSystemByStateConstraints`). -/
def toLace : Lace.System σ κ (StateViolation κ σ) where
  initStates := sys.initStates
  expand s :=
    let ts := sys.tr th s
    { succs := ts.successes, violations := violationsOf params th s ts }

/-! ### What a reported violation means -/

/-- `s` exhibits the violation: it violates exactly the invariants `names` of a
`safetyFailure names`, has the failing transition of an `assertionFailure`, and has no successor
and is not terminating for a `deadlock`. -/
def ExhibitsViolation (s : σ) : StateViolation κ σ → Prop
  | .safetyFailure names => violatedInvariantNames params th s = names ∧ names ≠ []
  | .assertionFailure failed => failed ∈ (sys.tr th s).failures
  | .deadlock => (sys.tr th s).successes = [] ∧ params.terminating.holdsOn th s = false

theorem mem_violationsOf_iff {s : σ} {v : StateViolation κ σ} :
    v ∈ violationsOf params th s (sys.tr th s) ↔ ExhibitsViolation sys params s v := by
  cases v <;> simp [violationsOf, ExhibitsViolation] ; grind

theorem toLace_reachable_iff {s : σ} : (toLace sys params).reachable s ↔ sys.reachable s := by
  constructor <;> intro h
  · induction h with
    | init s hs => exact .init s hs
    | step s s' _ hs' ih => exact .step s s' ih ⟨_, hs'⟩
  · induction h with
    | init s hs => exact .init s hs
    | step s s' _ hs' ih => exact .step s s' ih hs'.choose_spec

/-- A violation at the end of a trace is real: `sys` reaches the last state of the trace, which
exhibits the violation. `Lace.searchResult_sound` and the soundness of the simulation give the
premises. -/
theorem reachable_and_exhibitsViolation {v : StateViolation κ σ} {t : Lace.Trace σ κ}
    (ht : t.isValid (toLace sys params)) (hv : v ∈ ((toLace sys params).expand t.lastState).violations) :
    sys.reachable t.lastState ∧ ExhibitsViolation sys params t.lastState v :=
  ⟨(toLace_reachable_iff sys params).mp ht.reachable, (mem_violationsOf_iff _ params).mp hv⟩

end

end Veil.ModelChecker
