module

public import Actions
public import Pipeline
import all Veil.Core.Tools.LivenessMC.LivenessMC

/-! The owner supplies a separate mask for the state atoms (including
Enabled) and the edge atoms of each selected temporal property. Atom i
occupies bit i. Decode in declaration order, as in stateLabel/edgeLabel. -/

@[expose] public section

namespace GenericLasso.Interned
open Lasso Veil.LivenessMC

variable {ρ σ κ : Type}

def letter (count : Nat) (w : Word) : Std.HashSet Nat :=
  if w = 0 then ∅
  else if count = 1 then
    if w.getLsbD 0 then (∅ : Std.HashSet Nat).insert 0 else ∅
  else
    (List.range (min count 64)).foldl (init := ∅) fun acc i =>
      if w.getLsbD i then acc.insert i else acc

structure Labels (σ κ : Type) where
  pack : σ → Word
  packEdge : κ → Word
  query : Lean.Name → Word
  compute : Word → Word → Word

/-- State query q and edge query q+1 describe a property. -/
def Labels.step (l : Labels σ κ) (actions : σ → List (κ × σ)) (p : LivenessProperty ρ σ κ) :
    LSys.StepFn Nat σ := fun s =>
  let q := l.query p.name
  let decode := letter p.atoms.length
  (((actions s).map fun (a, t) => (decode (l.compute (l.packEdge a) (q+1)), t)).toArray,
    decode (l.compute (l.pack s) q))

def Labels.Correct (l : Labels σ κ) (m : LassoSpec.Model ρ σ κ) : Prop :=
  letI := m.labelBEq
  letI := m.labelHash
  ∀ p ∈ m.properties, p.atoms.length ≤ 64 ∧
    ∀ s, l.step m.successors p s = sysStepOf m.restricted p m.theoryValue s

/-- Use both verified native calls when Lasso loads or peeks at a system state. -/
def solve (m : LassoSpec.Model ρ σ κ) (driver : Driver (Table m))
    (l : Labels σ κ) (actions : σ → List (κ × σ)) : m.Result :=
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  match m.params.violatedAssumptions m.theoryValue with
  | [] => .ok (LassoSpec.Model.checkProperties
      (fun p => (checkFair driver p.φ m.restricted.initStates (l.step actions p) p.isEdgeAtom).map
        Prod.fst) m.properties)
  | names => .error names

private theorem property_congr (ps : List (LivenessProperty ρ σ κ))
    (f g : LivenessProperty ρ σ κ → EmptinessResult σ) (h : ∀ p ∈ ps, f p = g p) :
    LassoSpec.Model.checkProperties f ps = LassoSpec.Model.checkProperties g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [LassoSpec.Model.checkProperties, LassoSpec.Model.checkProperties,
        h p (.head _), ih (fun q hq => h q (.tail _ hq))]

theorem solve_eq (m : LassoSpec.Model ρ σ κ) {driver : Driver (Table m)}
    {l : Labels σ κ} {actions : σ → List (κ × σ)} (hd : driver = reference)
    (hl : l.Correct m) (ha : ∀ s, actions s = m.successors s) :
    solve m driver l actions = m.check := by
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  rw [funext ha]
  unfold solve LassoSpec.Model.check LassoSpec.Model.run
  cases m.params.violatedAssumptions m.theoryValue
  · apply congrArg Except.ok
    apply property_congr
    intro p hp
    rw [funext (hl p hp).2, checkFair_eq hd, checkRoute_interned]
    rfl
  · rfl

end GenericLasso.Interned
