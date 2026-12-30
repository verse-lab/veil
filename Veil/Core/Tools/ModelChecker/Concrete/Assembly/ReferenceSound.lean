module

public import Decode
public import Semantic
public import FifoComplete

/-!
For any model with a valid representation of its ordered rows, the original
bounded Lace search and the sequential assembly refinement satisfy the
semantic contract as well. This proof is independent of the register walk.
-/

@[expose] public section

namespace GenericLace.Fast
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec Native

variable {ρ σ κ : Type} {m : Model ρ σ κ} {pack : σ → W} {rows : Rows}
    {roots : List σ} {keys : List W}

private theorem all_safe (impl : ImplementsRows m pack rows roots)
    (safe : ∀ k, Reach rows (roots.map pack) k → rows k ≠ none) : Safe m := by
  have init : (system m).initStates = roots := congrArg Initial.states impl.initial
  refine ⟨congrArg Initial.assumptions impl.initial, ?_⟩
  intro s hs
  have reach : Reach rows (roots.map pack) (pack s) := by
    induction hs with
    | init s h => exact .root (List.mem_map.mpr ⟨s, init ▸ h, rfl⟩)
    | step u v hu edge ih =>
      obtain ⟨l, hl⟩ := edge
      have row := impl.expand u hu
      unfold rowKeys at row
      split at row
      · exact (safe _ ih row).elim
      · exact .step ih row (List.mem_map.mpr ⟨(l,v), hl, rfl⟩)
  have no := safe _ reach
  rw [impl.expand s hs, rowKeys] at no
  split at no
  · contradiction
  rename_i clean
  simp [reference] at clean
  intro kind
  cases kind with
  | assumptionFailure => exact fun h => h
  | safetyFailure =>
    rintro ⟨rfl, ne⟩
    exact ne clean.1.1
  | deadlock =>
    rintro ⟨empty, loop⟩
    exact Bool.noConfusion ((clean.2 empty).symm.trans loop)
  | assertionFailure =>
    rintro ⟨f, member, _⟩
    rw [clean.1.2] at member
    contradiction

private theorem fingerprint {count : Nat} {out : Output} {key : Nat} {kind : ViolationKind}
    {t : Trace ρ σ κ} {picks : TracePicks}
    (eq : decode m count out = some (.foundViolation key kind (some t) picks)) :
    key = m.fingerprint.view t.lastState := by
  unfold decode at eq
  split at eq
  · contradiction
  split at eq
  · simp only [recover, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, ModelCheckingResult.foundViolation.injEq] at eq
    obtain ⟨_, _, _, _, rfl, _, rfl, _⟩ := eq
    rfl
  · cases eq

/-- Each conclusive result of sequential Lean Lace is sound, including
the safe case. One extra step after the last key suffices for completion. -/
theorem reference_sound (valid : Valid keys rows) (size : keys.length < 2^40)
    (member : roots.map pack ⊆ keys) (small : (roots.map pack).length < 2^24)
    (impl : ImplementsRows m pack rows roots) (fuel : W) :
    Accepts m (.ofNat 64 (keys.length + 1)) fuel (m.check fuel.toNat) := by
  have tag := search_tag m pack rows roots impl fuel.toNat
  have decoded := decode_logged valid member small impl fuel.toNat
  cases ans : m.check fuel.toNat with
  | none =>
    rw [ans, checkedTag, Option.some.injEq] at tag
    have low : fuel.toNat ≤ keys.length := Nat.le_of_not_gt fun enough =>
      (complete valid member _ enough).1 tag
    rw [Accepts, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  | some r =>
    rw [ans] at tag
    cases r with
    | cancelled => contradiction
    | noViolationFound n reason =>
      cases reason with
      | earlyTermination => contradiction
      | exploredAllReachableStates =>
        rw [checkedTag, Option.some.injEq] at tag
        refine ⟨trivial, all_safe impl ?_⟩
        intro k path bad
        have signal := (correct_of_ne_zero fuel.toNat (by omega)).mpr ⟨k, path, bad⟩
        omega
    | foundViolation key kind t picks =>
      cases t with
      | none => contradiction
      | some t =>
        rw [checkedTag, Option.some.injEq] at tag
        obtain ⟨_, _, _, _, same, ok⟩ := violation_sound m pack rows roots impl fuel.toNat tag
        rw [ans] at same
        cases same
        exact ⟨ok, congrArg Initial.assumptions impl.initial, fingerprint (decoded.trans ans)⟩

theorem fifo_checks {returns : W → Output → Prop}
    (valid : Valid keys rows) (size : keys.length < 2^40)
    (member : roots.map pack ⊆ keys) (small : (roots.map pack).length < 2^24)
    (impl : ImplementsRows m pack rows roots)
    (linked : MatchesLace m (roots.map pack).length returns) :
    Checks m (.ofNat 64 (keys.length + 1)) (decode m (roots.map pack).length) returns := by
  intro fuel
  obtain ⟨out, call, eq, _⟩ := linked fuel
  exact ⟨out, call, eq.symm ▸ reference_sound valid size member small impl fuel⟩

end GenericLace.Fast
