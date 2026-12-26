module

public import Search
public import Veil.Core.Tools.ModelChecker.Concrete.Checker

@[expose] public section

namespace ActionCodegen.Search
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

variable {ρ σ κ σₕ : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (params : SearchParameters ρ σ)

/-- Check assumptions before spending any fuel, as in `findReachableThen`.
On completion, Veil's `searchResult` recovers the violation trace and its picks.
`none` means the sequential loop still needed another step when fuel ran out. -/
def boundedResult [Inhabited σₕ] (picks : Unit → PickSource σ κ) (fuel : Nat) :
    Option (ModelCheckingResult ρ σ κ σₕ) :=
  let names := params.violatedAssumptions th
  if !names.isEmpty then some (.foundViolation default (.assumptionFailure names) none {})
  else
    let z := restrictSystemByStateConstraints sys params th
    let c := run (fp := fp) (T := T) z params (z.tr th) fuel
    if h : c.base.finished.isSome then
      have sound := (run_invs (fp := fp) (T := T) z params fuel).2
      some (searchResult z (fun _ => (picks ()).restrictByStateConstraints params th)
        params c.base (logLookup c.log) c.log.size
        (sound.elim fun rep h => h.elim fun dep h =>
          ⟨rep, dep, h.log_invs, h.toViolationTerminationSound⟩) h)
    else none

private theorem run_stable (fuel : Nat)
    (h : (run (fp := fp) (T := T) sys params (sys.tr th) fuel).base.finished.isSome)
    (n : Nat) :
    run (fp := fp) (T := T) sys params (sys.tr th) (fuel + n) =
      run sys params (sys.tr th) fuel := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance params th (sys.tr th) (run sys params (sys.tr th) (fuel + n)) = _
    rw [ih, advance]
    exact ite_eq_left h

/-- More fuel preserves a completed result, including its trace and recovered picks. -/
theorem boundedResult_stable [Inhabited σₕ] (picks : Unit → PickSource σ κ) (fuel : Nat)
    (h : (boundedResult (fp := fp) (T := T) sys params picks fuel).isSome)
    (n : Nat) :
    boundedResult (fp := fp) (T := T) sys params picks (fuel + n) =
      boundedResult (fp := fp) (T := T) sys params picks fuel := by
  dsimp only [boundedResult] at h ⊢
  split
  · rfl
  next ha =>
    rw [ite_eq_right ha] at h
    split at h
    next hf =>
      have eq := run_stable (fp := fp) (T := T)
        (restrictSystemByStateConstraints sys params th) params fuel hf n
      simp only [eq]
    next => contradiction

/-- The 64-bit return tag omits counts, names, fingerprints, traces and picks.
Tag 0 means fuel exhausted, 1 means complete with no violation, and 2 means
early termination with no violation reported (a depth bound in sequential Lace).
Tags 3–6 identify assumption failure, safety failure, deadlock and assertion
failure respectively. Tag 7 is reserved for cancellation by an external caller. -/
def verdict : Option (ModelCheckingResult ρ σ κ σₕ) → BitVec 64
  | none => 0
  | some (.noViolationFound _ .exploredAllReachableStates) => 1
  | some (.noViolationFound _ (.earlyTermination _)) => 2
  | some (.foundViolation _ (.assumptionFailure _) _ _) => 3
  | some (.foundViolation _ (.safetyFailure _) _ _) => 4
  | some (.foundViolation _ .deadlock _ _) => 5
  | some (.foundViolation _ (.assertionFailure _) _ _) => 6
  | some .cancelled => 7

omit fp in
theorem verdict_eq_zero_iff (result : Option (ModelCheckingResult ρ σ κ σₕ)) :
    verdict result = 0 ↔ result = none := by
  unfold verdict
  split <;> simp

end ActionCodegen.Search
