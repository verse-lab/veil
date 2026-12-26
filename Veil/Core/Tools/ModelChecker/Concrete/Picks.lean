module

public import Lace.Core.Basic
public import Lace.Core.Trace
public import Veil.Core.Tools.ModelChecker.LaceSystem
public import Veil.Util.ValueDisplay

@[expose] public section

/-! # The picks of a counterexample trace

The model checker (`Lace`) knows nothing about picks. It reports a violation with a trace, which
records the positions of its states in the system, and the picks are looked up at these positions
in the module's pick source. -/

namespace Veil.ModelChecker
open Lean

/-- A transition label with the picks that led to the transition, as `PickSource` gives them. -/
structure LabelWithPicks (l : Type) where
  label : l
  picks : List Choice

/-- Where the picks of a counterexample trace come from: a system's initial states and transitions,
for a fixed theory, computed with the picks logged and in the same positions as the system's. It is
not a transition system: nothing is proved about it, and recovery checks the states it gives
against the fingerprints of the trace before taking their picks. -/
structure PickSource (σ l : Type) where
  /-- The initial states, each with the picks that led to it. -/
  initStates : List (σ × List Choice)
  /-- The transitions out of a state, each labelled with the picks that led to it. -/
  tr : σ → Transitions (LabelWithPicks l) Int σ

/-- `src` restricted as `restrictSystemByStateConstraints` restricts the system whose picks it
gives, so that its initial states and transitions stay in the positions of the restricted system's. -/
@[inline]
def PickSource.restrictByStateConstraints {ρ σ κ : Type} (src : PickSource σ κ)
  (params : SearchParameters ρ σ) (th : ρ) : PickSource σ κ :=
  if params.stateConstraints.isEmpty then src else {
    initStates := src.initStates.filter fun (st, _) => params.satisfiesConstraints th st
    tr := fun st =>
      let ts := src.tr st
      { successes := ts.successes.filter fun (_, st') => params.satisfiesConstraints th st',
        failures := ts.failures.filter fun f => params.satisfiesConstraints th f.state }
  }

namespace Concrete

variable {ρ σ κ σₕ : Type} [fp : Lace.StateFingerprint σ σₕ]

/-! ### The picks of a recovered trace

The search runs `sys`, which does not log picks; `src` gives the initial states and transitions of
the same system computed with the picks logged, each with the picks that led to it. Nothing in the
proofs relates the two, so the picks of a trace recovered in `sys` are best effort: the initial
state of the trace looks up the initial state at the same position in `src`, and each step the
transition at the same position from the same pre-state; the picks are taken only if the state
found there has the fingerprint that the trace has. -/

variable (src : PickSource σ κ)

/-- The picks of the `idx`-th initial state in `src`, if it has fingerprint `x`. -/
def picksOfInit (idx : Nat) (x : σₕ) : Option (List Choice) := do
  let (s, picks) ← src.initStates[idx]?
  if fp.view s == x then some picks else none

/-- The picks of the `idx`-th success of `s` in `src`, if it leads to a state of fingerprint `x`. -/
def picksOfSuccess (s : σ) (idx : Nat) (x : σₕ) : Option (List Choice) := do
  let (l, s') ← (src.tr s).successes[idx]?
  if fp.view s' == x then some l.picks else none

/-- The picks of the first assertion failure of `s` with exception `e` in `src`, if it leads to a
state of fingerprint `x`. -/
def picksOfFailure (s : σ) (e : Int) (x : σₕ) : Option (List Choice) := do
  let f ← (src.tr s).failures.find? (·.error == e)
  if fp.view f.state == x then some f.label.picks else none

/-- The picks that `src` knows for the last step of the trace `t`, or for the assertion failure
`failed?` of `t.lastState`, if any: those of the first failure with the same exception. -/
def picksOfLast (t : Lace.Trace σ κ) (failed? : Option (FailedTransition κ Int σ)) : Option (List Choice) :=
  match failed?, t with
  | some f, t => picksOfFailure src t.lastState f.error (fp.view f.state)
  | none, .init idx s => picksOfInit src idx (fp.view s)
  | none, .step pre idx _ s => picksOfSuccess src pre.lastState idx (fp.view s)

/-- The JSON shown for the trace `t` under the theory `th`, whose last state has the violation `v`:
the states, each with the label of the transition that led to it, by their `Display`. The state of
an assertion failure comes last. `picks` gives the picks that led to a state, as `picksOfLast` does:
from the trace up to that state, or from `t` and the assertion failure. The state has them as
`"choices"`, an array of named values; if they are unknown or empty, it has no `"choices"`. -/
def traceToJson [Display ρ] [Display σ] [Display κ] (th : ρ) (t : Lace.Trace σ κ) (v : StateViolation κ σ)
    (picks : Lace.Trace σ κ → Option (FailedTransition κ Int σ) → Option (List Choice) := fun _ _ => none) :
    Json :=
  let failing := match v with
    | .assertionFailure f =>
      [("failing", toJson true) :: fieldsOf f.state (Display.display f.label) (picks t (some f))]
    | _ => []
  let states := (statesOf t failing).toArray.mapIdx fun i fields => Json.mkObj (("index", toJson i) :: fields)
  Json.mkObj
    [ ("theory", Display.display th),
      ("states", Json.arr states) ]
where
  /-- The states of a trace from the first to the last, in front of `rest`. -/
  statesOf : Lace.Trace σ κ → List (List (String × Json)) → List (List (String × Json))
    | t@(.init _ s), rest => fieldsOf s "after_init" (picks t none) :: rest
    | t@(.step pre _ l s), rest => statesOf pre (fieldsOf s (Display.display l) (picks t none) :: rest)
  /-- What is shown for a state, but for its index. -/
  fieldsOf (s : σ) (transition : Json) (choices? : Option (List Choice)) : List (String × Json) :=
    [("fields", Display.display s), ("transition", transition)] ++
      match choices? with
      | some choices@(_ :: _) => [("choices", toJson choices)]
      | _ => []

end Concrete

end Veil.ModelChecker
