module

public import Closure
import all Veil.Core.Tools.ModelChecker.Concrete.Checker

@[expose] public section

namespace LaceSpec.Model

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete ActionCodegen

variable {ρ σ κ : Type} (m : Model ρ σ κ)

/-- Run the sequential search once. Check that the last state was processed
without finishing and that the next step completes cleanly at the claimed size. -/
@[inline] def checkBoundary (count : Nat) : Bool :=
  letI := m.fingerprint
  letI := m.labels
  let th := m.theoryValue
  let z := m.constrained
  let next := Search.advance (σₕ := Nat) (T := m.table) m.params th (z.tr th)
  (m.params.violatedAssumptions th).isEmpty &&
    let c := Nat.repeat next count (SequentialSearchContext.initial z)
    c.base.finished.isNone &&
      let last := next c
      match last.base.finished with
      | some .exploredAllReachableStates =>
          last.base.violatingStates.isEmpty && last.log.size == count
      | _ => false

private theorem cleanResult {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (picks : Unit → PickSource σ κ) (params : SearchParameters ρ σ)
    [StateFingerprint σ Nat] (ctx : BaseSearchContext σ κ Nat)
    (look : LogLookup Nat κ) (n : Nat)
    (h : ∃ rep dep, LogInvariants sys look rep dep ∧ ctx.ViolationTerminationSound sys params rep)
    (done : ctx.finished.isSome)
    (reason : ctx.finished = some .exploredAllReachableStates)
    (clean : ctx.violatingStates = []) :
    searchResult sys picks params ctx look n h done =
      .noViolationFound n .exploredAllReachableStates := by
  unfold searchResult
  split <;> (try split) <;> grind

theorem checkBoundary_sound (count : Nat) (ok : m.checkBoundary count) :
    m.finishesAfter count := by
  letI := m.fingerprint
  letI := m.labels
  let z := m.constrained
  let atStep := Search.run (σₕ := Nat) (T := m.table) z m.params (z.tr m.theoryValue)
  unfold checkBoundary at ok
  obtain ⟨assumptions, wait, last⟩ := by
    simp only [Bool.and_eq_true] at ok
    exact ok
  change (atStep count).base.finished.isNone = true at wait
  change (match (atStep (count + 1)).base.finished with
    | some .exploredAllReachableStates =>
        (atStep (count + 1)).base.violatingStates.isEmpty &&
          (atStep (count + 1)).log.size == count
    | _ => false) = true at last
  split at last
  · rename_i reason
    obtain ⟨clean, size⟩ := Bool.and_eq_true_iff.mp last
    have done : (atStep (count + 1)).base.finished.isSome := by simp [reason]
    have pending := Option.isNone_iff_eq_none.mp wait
    dsimp only [atStep, z, constrained] at reason clean size done pending
    unfold finishesAfter check Search.boundedResult
    simp only [assumptions, Bool.not_true, Bool.false_eq_true, ite_false, pending,
      Option.isSome_none, dite_false, Option.isNone_none, Bool.true_and, done, dite_true]
    rw [cleanResult _ _ _ _ _ _ _ _ reason (List.isEmpty_iff.mp clean)]
    exact size
  · contradiction

end LaceSpec.Model
