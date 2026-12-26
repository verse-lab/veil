module

public import Omega
public import Path

/-!
Meaning of the result, independent of any algorithm, representation,
choice of counterexample or number of states explored.
-/

@[expose] public section

namespace LassoSpec.Model
open Lasso Veil.LivenessMC

variable {ρ σ κ : Type} (m : Model ρ σ κ) (p : LivenessProperty ρ σ κ)

def Holds : Prop :=
  ∀ r : Nat → LSys.Edge Nat σ,
    (LSys.toSpec (m.steps p) m.restricted.initStates (m.labels p)).isRun r →
    Formula.directSatisfies (LSys.valuation (m.labels p) r) p.φ

/-- Exactly the witness guarantee of Veil's checkFairInterned_nonEmpty_sat.
Lasso stores a leading copy of the loop entry before the repeating part. -/
def Counterexample (stem loop : List σ) : Prop :=
  ∃ r : Nat → LSys.Edge Nat σ,
    (LSys.toSpec (m.steps p) m.restricted.initStates (m.labels p)).isRun r ∧
    ¬ Formula.directSatisfies (LSys.valuation (m.labels p) r) p.φ ∧
    ∀ i, lassoAt stem loop.tail i = some (r i).1

def Sound : EmptinessResult σ → Prop
  | .empty _ => m.Holds p
  | .nonEmpty stem loop => m.Counterexample p stem loop

/-- Any two sound solvers agree on the verdict. The counts, stem and
loop need not match. -/
theorem Sound.holds_iff {m : Model ρ σ κ} {p : LivenessProperty ρ σ κ}
    {result : EmptinessResult σ} (h : m.Sound p result) :
    (∃ n, result = .empty n) ↔ m.Holds p := by
  cases result with
  | empty n => exact ⟨fun _ => h, fun _ => ⟨n, rfl⟩⟩
  | nonEmpty stem loop =>
    obtain ⟨r, hr, violation, _⟩ := h
    exact ⟨fun ⟨_, e⟩ => (nomatch e), fun all => (violation (all r hr)).elim⟩

/-- The current Lean implementation meets exactly this result specification.
Its proof is independent of every native implementation. -/
theorem interned_sound (fr : FiniteReach m.restricted.initStates (sysSucc m.restricted)) :
    m.Sound p (m.interned p) := by
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  have finite : FiniteReach m.restricted.initStates (LSys.targets (m.steps p)) := by
    rw [steps, targets_sysStepsLabelled]
    exact fr
  unfold interned
  rw [checkRoute_interned]
  cases h : checkFairInterned m.restricted p with
  | empty n => exact checkFairInterned_empty_unsat _ _ finite h
  | nonEmpty stem loop =>
    have w := checkFairInterned_nonEmpty_sat _ _ finite h
    change m.Counterexample p (stem.map Prod.fst) (loop.map Prod.fst)
    unfold Counterexample
    rw [show (loop.map Prod.fst).tail = loop.tail.map Prod.fst by cases loop <;> rfl]
    exact w

end LassoSpec.Model

namespace GenericLasso.Fast
open GenericLace.Native

/-- A native checker may use any result representation, traversal and
witness. A budget at least `sufficient` must produce a conclusive answer.
Every completed answer must satisfy the original temporal property
contract, even below that budget. -/
def Checks {ρ σ κ Raw : Type} (m : LassoSpec.Model ρ σ κ) (sufficient : W)
    (report : Lean.Name → Raw → Option (Lasso.EmptinessResult σ))
    (returns : Lean.Name → W → Raw → Prop) : Prop :=
  m.params.violatedAssumptions m.theoryValue = [] ∧
  ∀ p ∈ m.properties, ∀ fuel : W, ∃ raw,
    returns p.name fuel raw ∧
    match report p.name raw with
    | none => fuel.toNat < sufficient.toNat
    | some result => m.Sound p result

/-- At the promised budget there must be a decoded, conclusive answer. -/
theorem Checks.conclusive {ρ σ κ Raw : Type} {m : LassoSpec.Model ρ σ κ} {sufficient : W}
    {report : Lean.Name → Raw → Option (Lasso.EmptinessResult σ)}
    {returns : Lean.Name → W → Raw → Prop} (h : Checks m sufficient report returns)
    (p : Veil.LivenessMC.LivenessProperty ρ σ κ) (hp : p ∈ m.properties)
    (fuel : W) (enough : sufficient ≤ fuel) :
    ∃ raw result, returns p.name fuel raw ∧ report p.name raw = some result ∧ m.Sound p result := by
  obtain ⟨raw, call, valid⟩ := h.2 p hp fuel
  cases answer : report p.name raw with
  | none =>
    rw [answer] at valid
    exact False.elim (Nat.not_lt.mpr (BitVec.le_def.mp enough) valid)
  | some result =>
    rw [answer] at valid
    exact ⟨raw, result, call, answer, valid⟩

abbrev Witness (σ : Type) := Lean.Name → List W → Option (List σ × List σ)

def WitnessCorrect {ρ σ κ : Type} (m : LassoSpec.Model ρ σ κ)
    (roots : Lean.Name → List W) (rows : Rows) (witness : Witness σ) : Prop :=
  ∀ p ∈ m.properties, ∀ xs k, Path rows (roots p.name) xs k → rows k = none →
    ∃ stem loop, witness p.name xs = some (stem, loop) ∧ m.Counterexample p stem loop

end GenericLasso.Fast
