module

public import Veil.Core.Tools.ModelChecker.Concrete.Sequential
import all Veil.Core.Tools.ModelChecker.Concrete.Sequential

/-!
The pure, sequential part of Lace. One unit of fuel permits one call to Veil's
`bfsStep`, including the final empty-queue call. A finished search stays finished.
The IO loop's progress reports and cancellation checks are outside this model.
-/

@[expose] public section

namespace ActionCodegen.Search
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

variable {ρ σ κ σₕ : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ] [LabelTable κ T]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (params : SearchParameters ρ σ)

def advance (th : ρ) (tr : σ → Transitions κ Int σ)
    (ctx : SequentialSearchContext σ κ σₕ T) : SequentialSearchContext σ κ σₕ T :=
  if ctx.base.hasFinished then ctx else ctx.bfsStep params th (fun _ => tr)

/-- Use Veil's original initial states, fingerprints, queue, log and counters. -/
def run (tr : σ → Transitions κ Int σ) (fuel : Nat) : SequentialSearchContext σ κ σₕ T :=
  Nat.repeat (advance params th tr) fuel (SequentialSearchContext.initial sys)

theorem run_invs (fuel : Nat) :
    let c := run (fp := fp) (T := T) sys params (sys.tr th) fuel
    SequentialSearchContextInvariants sys params none c ∧
      ∃ rep dep, c.LogSound sys params rep dep := by
  induction fuel with
  | zero => exact SequentialSearchContext.initial_invs sys params
  | succ n ih =>
    dsimp only [run, Nat.repeat, advance]
    split
    · exact ih
    · rename_i h
      exact ⟨SequentialSearchContext.bfsStep_preserves_invs params th
        (Bool.eq_false_iff.mpr h) ih.1,
        SequentialSearchContext.bfsStep_log_sound params th ih.2⟩

variable {tr : σ → Transitions κ Int σ}
  (agree : ∀ s, sys.reachable s → tr s = sys.tr th s)

include agree

private theorem advance_eq (ctx : SequentialSearchContext σ κ σₕ T)
    (inv : SequentialSearchContextInvariants sys params none ctx) :
    advance params th tr ctx = advance params th (sys.tr th) ctx := by
  unfold advance
  split
  · rfl
  rcases ctx with ⟨base, stats, log, q⟩
  unfold SequentialSearchContext.bfsStep
  dsimp only
  rcases h : q.dequeue? with _ | ⟨⟨key, s, depth⟩, tail⟩
  · rfl
  have hr := (inv.queue_sound key s ⟨depth, fQueue.mem_of_dequeue _ _ _ h⟩).1
  dsimp only
  rw [agree s hr]

/-- Equality of ordered transitions, including failures, suffices on reachable states.
The result includes the complete queue, violation records, action statistics and log. -/
theorem run_eq (fuel : Nat) :
    run (fp := fp) (T := T) sys params tr fuel = run sys params (sys.tr th) fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    change advance params th tr (run sys params tr n) =
      advance params th (sys.tr th) (run sys params (sys.tr th) n)
    rw [ih]
    exact advance_eq sys params agree _ (run_invs sys params n).1

/-- Once exploration finishes normally, the specialized log contains exactly the
reachable fingerprints, provided distinct reachable states have distinct fingerprints. -/
theorem mem_log_iff (fuel : Nat)
    (done : (run (fp := fp) (T := T) sys params tr fuel).base.finished =
      some .exploredAllReachableStates)
    (inj : Function.InjectiveOn fp.view sys.reachable) (key : σₕ) :
    key ∈ (run (fp := fp) (T := T) sys params tr fuel).log ↔
      ∃ s, sys.reachable s ∧ key = fp.view s := by
  rw [run_eq sys params agree] at done ⊢
  have inv := (run_invs (fp := fp) (T := T) sys params fuel).1
  refine ⟨inv.visited_sound key, ?_⟩
  rintro ⟨s, hs, rfl⟩
  exact SequentialSearchContext.bfs_completeness sys params inv done inj s hs

/-- A separately implemented loop can use any representation with a partial decoder.
The implementation must establish initialization and simulate one guarded step,
including preserving a finished context. Neither obligation is assumed for any backend. -/
theorem native_eq {α : Type} (initial : α) (next : α → α)
    (decode : α → Option (SequentialSearchContext σ κ σₕ T))
    (init : decode initial = some (SequentialSearchContext.initial sys))
    (simulate : ∀ a c, decode a = some c →
      SequentialSearchContextInvariants sys params none c →
      decode (next a) = some (advance params th tr c)) (fuel : Nat) :
    decode (Nat.repeat next fuel initial) = some (run sys params (sys.tr th) fuel) := by
  induction fuel with
  | zero => exact init
  | succ n ih =>
    have inv := (run_invs (fp := fp) (T := T) sys params n).1
    have h := simulate _ _ ih inv
    rw [advance_eq sys params agree _ inv] at h
    exact h

end ActionCodegen.Search
