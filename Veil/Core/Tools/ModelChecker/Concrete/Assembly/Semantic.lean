module

public import Veil.Core.Tools.ModelChecker.Concrete.LaceInput

/-!
Semantic contract for a bounded safety checker. Only the constrained
transition system and its safety properties enter this specification.
The implementation supplies its own result representation, traversal
and sufficient budget.
-/

@[expose] public section

namespace GenericLace.Fast
open Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ α : Type} (m : Model ρ σ κ)

/-- A safe verdict rules out safety failures, deadlocks and assertion
failures from *all* states reachable within the owner's constraints. -/
def Safe : Prop :=
  let sys := restrictSystemByStateConstraints m.system m.params m.theoryValue
  m.params.violatedAssumptions m.theoryValue = [] ∧
  ∀ s, sys.reachable s → ∀ kind, ¬ ExhibitsViolation sys m.params s kind

/-- Veil validates the theory, initial state, successful steps, exhibited
violation and any failing assertion step. A traceless violation must name
the nonempty list of failed assumptions. A traced failure must also use
the actual fingerprint and have passed the assumption checks. -/
def Sound (r : ModelCheckingResult ρ σ κ Nat) : Prop :=
  let sys := restrictSystemByStateConstraints m.system m.params m.theoryValue
  ResultSound sys m.params r ∧
  match r with
  | .foundViolation _ _ none _ => True
  | .foundViolation key _ (some t) _ =>
      m.params.violatedAssumptions m.theoryValue = [] ∧ key = m.fingerprint.view t.lastState
  | .noViolationFound _ .exploredAllReachableStates => Safe m
  | .noViolationFound _ (.earlyTermination _) | .cancelled => False

/-- Below the stated budget a checker may exhaust its fuel. Every answer
it does give, even below that budget, must be sound. -/
def Accepts (sufficient fuel : BitVec 64) : Option (ModelCheckingResult ρ σ κ Nat) → Prop
  | none => fuel < sufficient
  | some r => Sound m r

/-- `returns fuel raw` must assert the existence of legal inputs and
the return of `raw` on every legal call. A machine-word
budget guarantees that the sufficient budget itself is callable. -/
def Checks (sufficient : BitVec 64)
    (recover : α → Option (ModelCheckingResult ρ σ κ Nat))
    (returns : BitVec 64 → α → Prop) : Prop :=
  ∀ fuel, ∃ raw, returns fuel raw ∧ Accepts m sufficient fuel (recover raw)

variable {m} {sufficient : BitVec 64}
  {recover : α → Option (ModelCheckingResult ρ σ κ Nat)}
  {returns : BitVec 64 → α → Prop}

/-- The last state of any valid trace is reachable. -/
private theorem trace_reachable {sys : Veil.RelationalTransitionSystem ρ σ κ}
    {t : Trace ρ σ κ} (valid : t.isValid sys) : sys.reachable t.theory t.lastState := by
  suffices walk : ∀ (steps : StepList σ κ) (s : σ), sys.reachable t.theory s →
      StepList.validFrom sys t.theory s steps →
      sys.reachable t.theory (Steps.getLastStateD ⟨steps⟩ s) by
    exact walk t.steps.toList _ (.init _ valid.1 valid.2) valid.3
  intro steps
  induction steps with
  | nil => exact fun _ reached _ => reached
  | cons step tail ih =>
    intro s reached ok
    rw [Steps.getLastD_prepend_same]
    exact ih _ (.step _ _ reached ⟨step.transitionLabel, ok.1⟩) ok.2

/-- A sound answer reports safety exactly when the constrained model
is safe. No count, shortest path or order of exploration is prescribed. -/
theorem Sound.safe_iff {r : ModelCheckingResult ρ σ κ Nat} (h : Sound m r) :
    Safe m ↔ ∃ n, r = .noViolationFound n .exploredAllReachableStates := by
  cases r with
  | foundViolation key kind via picks =>
    constructor
    · intro safe
      have valid := h.1
      cases via with
      | none =>
        obtain ⟨names, _, eq, ne⟩ := valid
        exact (ne (eq.trans safe.1)).elim
      | some t =>
        obtain ⟨ok, theory, exhibited, _⟩ := valid
        have reaches := trace_reachable ok
        rw [theory] at reaches
        let sys := restrictSystemByStateConstraints m.system m.params m.theoryValue
        exact (safe.2 _ (sys.reachable_equiv_relational.mpr reaches) kind exhibited).elim
    · rintro ⟨_, eq⟩
      cases eq
  | noViolationFound n reason =>
    cases reason with
    | exploredAllReachableStates => exact ⟨fun _ => ⟨n, rfl⟩, fun _ => h.2⟩
    | earlyTermination => exact False.elim h.2
  | cancelled => exact False.elim h.2

/-- At any sufficient budget there is a concrete, conclusive result. -/
theorem Checks.conclusive (h : Checks m sufficient recover returns)
    (fuel : BitVec 64) (enough : sufficient ≤ fuel) :
    ∃ raw r, returns fuel raw ∧ recover raw = some r ∧ Sound m r ∧
      (Safe m ↔ ∃ n, r = .noViolationFound n .exploredAllReachableStates) := by
  obtain ⟨raw, call, valid⟩ := h fuel
  cases answer : recover raw with
  | none =>
    rw [answer] at valid
    exact False.elim (BitVec.not_lt.mpr enough valid)
  | some r =>
    rw [answer] at valid
    exact ⟨raw, r, call, answer, valid, Sound.safe_iff valid⟩

end GenericLace.Fast
