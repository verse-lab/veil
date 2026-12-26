module

public import Veil.Core.Tools.LivenessMC.LassoInput

/-!
The assembly search targets the product with the TGBA for the negated
property. Lasso's pumping and run construction identify finite accepting
cycles of this product with violations on infinite labelled runs. This also
lets us compare verdicts with Veil's default search, which handles fairness
separately and can return a different witness or exploration count.
-/

@[expose] public section

namespace LassoSpec
open Lasso Veil.LivenessMC

variable {ρ σ κ : Type}

/-- Compile the negation of the whole property, including fairness. -/
def automaton (p : LivenessProperty ρ σ κ) : TGBA Nat :=
  (ltl3ba (p.φ.toNNF false)).get (ltl3ba_isSome _)

theorem automaton_spec (p : LivenessProperty ρ σ κ) :
    ltl3ba (p.φ.toNNF false) = some (automaton p) :=
  (Option.some_get _).symm

namespace Model

variable (m : Model ρ σ κ) (p : LivenessProperty ρ σ κ)

abbrev steps := sysStepsLabelled m.restricted (edgeLabelling p)

abbrev labels :=
  letI := m.labelBEq
  letI := m.labelHash
  sysLabelOf m.restricted p m.theoryValue

/-- On deadlock, Lasso stutters with no action atoms. At each position
the run reads the state and enabled atoms together with the edge atoms. -/
def ViolatingRun : Prop :=
  ∃ r : Nat → LSys.Edge Nat σ,
    (LSys.toSpec (m.steps p) m.restricted.initStates (m.labels p)).isRun r ∧
    ¬ Formula.directSatisfies (LSys.valuation (m.labels p) r) p.φ

abbrev productSucc (a : TGBA Nat) :=
  TGBAProduct.getSuccessors a (m.steps p) (m.labels p)

abbrev productMarks (a : TGBA Nat) :=
  letI := m.stateBEq
  letI := m.stateHash
  TGBAProduct.edgeMarks a (m.steps p) (m.labels p)

abbrev interned :=
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  checkRoute .interned m.restricted p

variable (fr : FiniteReach m.restricted.initStates (sysSucc m.restricted))

include fr

private theorem finiteSteps :
    FiniteReach m.restricted.initStates (LSys.targets (m.steps p)) := by
  rw [steps, targets_sysStepsLabelled]
  exact fr

/-- The stem ends at the cycle head. The cycle includes the return edge
and must take at least one step even when there are no acceptance marks. -/
theorem violatingRun_iff {a : TGBA Nat} (ha : ltl3ba (p.φ.toNNF false) = some a) :
    m.ViolatingRun p ↔ Nonempty (TAcceptingCycle
      (TGBAProduct.initialStates a m.restricted.initStates)
      (m.productSucc p a) (m.productMarks p a) a.numAcceptSets) := by
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  constructor
  · rintro ⟨r, hr, hbad⟩
    obtain ⟨_, _, hrun, hacc⟩ := TGBAProduct.gsp_correct2 a (m.steps p) (m.labels p)
      m.restricted.initStates hr ((ltl3ba_accepts _ ha _).mpr
        ((Formula.toNNF_correct_neg _ p.φ).mp hbad))
    have fin := modelCheckTGBA_finiteReach p.φ m.restricted.initStates (m.steps p)
      (m.labels p) (m.finiteSteps p fr) ha
    obtain ⟨cycle, _⟩ := TGBAProduct.exists_TAcceptingCycle_of_acceptingRun a (m.steps p)
      (m.labels p) m.restricted.initStates fin hrun hacc
    exact ⟨cycle⟩
  · rintro ⟨cycle⟩
    obtain ⟨r, hr, hacc, _⟩ := TGBAProduct.exists_run_of_TAcceptingCycle a (m.steps p)
      (m.labels p) m.restricted.initStates cycle
    exact ⟨r, hr, (Formula.toNNF_correct_neg _ p.φ).mpr ((ltl3ba_accepts _ ha _).mp hacc)⟩

/-- The default checker reports a counterexample exactly for a violating run. -/
theorem interned_iff :
    (∃ stem loop, m.interned p = .nonEmpty stem loop) ↔ m.ViolatingRun p := by
  letI := m.stateBEq
  letI := m.stateHash
  letI := m.lawful
  letI := m.stateDefault
  letI := m.labelBEq
  letI := m.labelHash
  unfold interned
  rw [checkRoute_interned]
  cases h : checkFairInterned m.restricted p with
  | empty n =>
    constructor
    · rintro ⟨_, _, hne⟩
      contradiction
    · rintro ⟨r, hr, hbad⟩
      exact False.elim (hbad (checkFairInterned_empty_unsat _ _ (m.finiteSteps p fr) h r hr))
  | nonEmpty stem loop =>
    obtain ⟨r, hr, hbad, _⟩ := checkFairInterned_nonEmpty_sat _ _ (m.finiteSteps p fr) h
    exact ⟨fun _ => ⟨r, hr, hbad⟩, fun _ => ⟨stem.map Prod.fst, loop.map Prod.fst, rfl⟩⟩

private theorem properties_fail_iff (ps : List (LivenessProperty ρ σ κ)) :
    (∃ name stem loop, (name, .nonEmpty stem loop) ∈ checkProperties m.interned ps) ↔
      ∃ q ∈ ps, m.ViolatingRun q := by
  induction ps with
  | nil => simp [checkProperties]
  | cons q qs ih =>
    cases h : m.interned q with
    | empty n =>
      have good : ¬ m.ViolatingRun q := by rw [← m.interned_iff q fr, h]; simp
      simp [checkProperties, h, ih, good]
    | nonEmpty stem loop =>
      have bad := (m.interned_iff q fr).mp ⟨stem, loop, h⟩
      simp [checkProperties, h, bad]

/-- With valid assumptions, stopping at the first failed property still
reports a failure exactly when some property has a violating run. -/
theorem check_fails_iff (hass : m.params.violatedAssumptions m.theoryValue = []) :
    (∃ records name stem loop, m.check = .ok records ∧ (name, .nonEmpty stem loop) ∈ records) ↔
      ∃ q ∈ m.properties, m.ViolatingRun q := by
  have result : m.check = .ok (checkProperties m.interned m.properties) := by
    unfold check run
    rw [hass]
  simp only [result, Except.ok.injEq]
  simp [m.properties_fail_iff fr]

end Model
end LassoSpec
