module

public import Veil.Core.Tools.LivenessMC.LivenessMC
import all Veil.Core.Tools.LivenessMC.LivenessMC

/-!
The pure observations of a fresh, uncancelled temporal check. The model
owner chooses the properties and the instances used by Lasso. A native
routine supplies successful labelled steps after state constraints.
-/

@[expose] public section

namespace LassoSpec
open Veil Veil.ModelChecker Veil.LivenessMC

structure Model (ρ σ κ : Type) where
  theoryValue : ρ
  system : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) theoryValue
  params : SearchParameters ρ σ
  properties : List (LivenessProperty ρ σ κ)
  stateBEq : BEq σ
  stateHash : Hashable σ
  lawful : @LawfulBEq σ stateBEq
  stateDefault : Inhabited σ
  stateJson : Lean.ToJson σ
  labelBEq : BEq κ
  labelHash : Hashable κ

variable {ρ σ κ : Type}

def capture {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (params : SearchParameters ρ σ) (ps : List (LivenessProperty ρ σ κ))
    [b : BEq σ] [h : Hashable σ] [l : LawfulBEq σ] [i : Inhabited σ]
    [j : Lean.ToJson σ] [bl : BEq κ] [hl : Hashable κ] : Model ρ σ κ :=
  ⟨th, sys, params, ps, b, h, l, i, j, bl, hl⟩

namespace Model

variable (m : Model ρ σ κ)

abbrev State (_ : Model ρ σ κ) := σ
abbrev Label (_ : Model ρ σ κ) := κ
abbrev restricted := restrictSystemByStateConstraints m.system m.params m.theoryValue

/-- All successful actions in their exact order, including repeated outcomes.
Lasso itself handles empty lists by stuttering. -/
def successors (s : σ) : List (κ × σ) :=
  (m.restricted.tr m.theoryValue s).successes

/-- The first failed property ends the run. Each preceding result records
its explored count. The failing result carries the projected stem and loop. -/
def checkProperties (run : LivenessProperty ρ σ κ → Lasso.EmptinessResult σ) :
    List (LivenessProperty ρ σ κ) → List (Lean.Name × Lasso.EmptinessResult σ)
  | [] => []
  | p :: ps =>
    match run p with
    | .empty n => (p.name, .empty n) :: checkProperties run ps
    | .nonEmpty stem loop => [(p.name, .nonEmpty stem loop)]

abbrev Result (_ : Model ρ σ κ) :=
  Except (List Lean.Name) (List (Lean.Name × Lasso.EmptinessResult σ))

def run (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ
    (Transitions κ Int σ) m.theoryValue) : m.Result :=
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  match m.params.violatedAssumptions m.theoryValue with
  | [] => .ok (checkProperties (fun p => checkRoute .interned sys p) m.properties)
  | names => .error names

/-- The same route, restricted system and property list as the default temporal command. -/
def check : m.Result := m.run m.restricted

/-- Replace only the action callback. In particular this does not evaluate
the original actions to compute enabled labels or edge atoms. -/
def checkWith (actions : σ → List (κ × σ)) : m.Result :=
  m.run { m.restricted with tr := fun _ s => ⟨actions s, []⟩ }

/-- The interned Lasso callback observes exactly the successful labelled
edges. It ignores failed assertions, as in the ordinary temporal command. -/
theorem checkWith_eq {actions : σ → List (κ × σ)} (eq : ∀ s, actions s = m.successors s) :
    m.checkWith actions = m.check := by
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  have same : (fun p => checkRoute (th := m.theoryValue) .interned { m.restricted with tr := fun _ s => ⟨actions s, []⟩ } p) =
      (fun p => checkRoute .interned m.restricted p) := by
    funext p
    rw [checkRoute_interned, checkRoute_interned, funext eq]
    rfl
  unfold checkWith check run
  simp only [same]

end Model
end LassoSpec
