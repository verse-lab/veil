module

public import Lace.Core.TraceRecovery
public import Lace.Util.Function

public section

namespace Lace

/-- The result of a search. -/
inductive Result (σ κ σₕ ν : Type) where
  /-- A violation of the state with fingerprint `fp`, and a trace that leads to that state. -/
  | foundViolation (fp : σₕ) (violation : ν) (trace : Trace σ κ)
  /-- Nothing is left to explore, and no violation was found. Fingerprint collisions may have hidden
  some reachable states. -/
  | normal (distinctStates : Nat)
  | reachedDepthBound (depth distinctStates : Nat)
  | cancelled
deriving Inhabited, Repr

variable {σ κ σₕ ν : Type} (sys : System σ κ ν)

/-- A reported violation has a valid trace ending at a state with that violation. A normal
result rules out violations at all reachable states if the fingerprint is injective there. -/
@[expose] def ResultSound [fp : StateFingerprint σ σₕ] : Result σ κ σₕ ν → Prop
  | .foundViolation _ v t => t.isValid sys ∧ v ∈ (sys.expand t.lastState).violations
  | .normal _ =>
    Function.InjectiveOn fp.view sys.reachable →
    ∀ s, sys.reachable s → (sys.expand s).violations = []
  | .reachedDepthBound _ _ | .cancelled => True

/-- The result of a finished search, with a trace for a violation, recovered in `sys` from the
search's log `look`: for some representatives, the log is sound, and so is the reason that `ctx`
records. The search has finished, so `ctx` records one. -/
def searchResult [fp : StateFingerprint σ σₕ]
  (ctx : BaseSearchContext σₕ ν) (look : LogLookup σₕ) (distinctCount : Nat)
  (h : ∃ rep dep, LogInvariants sys look rep dep ∧ TerminationSound sys rep ctx.finished)
  (h_fin : ctx.finished.isSome) :
  Result σ κ σₕ ν :=
  match hf : ctx.finished with
  | some (.foundViolation x v) =>
    .foundViolation x v (recoverTrace sys look x (h.imp fun _ h => h.imp fun _ h => h.1) (by
      obtain ⟨rep, dep, hinv, hterm⟩ := h ; rw [hf] at hterm ; obtain ⟨s, hs, -⟩ := hterm
      exact hinv.rep_mem x (by simp [hs])))
  | some (.reachedDepthBound _) =>
    -- No violation found within depth bound; report number of states explored
    .reachedDepthBound ctx.completedDepth distinctCount
  | some .cancelled =>
    -- The monitor stopped the search
    .cancelled
  | some .normal => .normal distinctCount
  | none => absurd h_fin (by simp [hf])

/-- The result of a finished search satisfies `ResultSound` given the log and termination
invariants and the absence of violations after normal termination under injectivity. -/
theorem searchResult_sound [fp : StateFingerprint σ σₕ]
  (ctx : BaseSearchContext σₕ ν) (look : LogLookup σₕ) (distinctCount : Nat)
  (h : ∃ rep dep, LogInvariants sys look rep dep ∧ TerminationSound sys rep ctx.finished)
  (h_fin : ctx.finished.isSome)
  (h_normal : ctx.finished = some .normal →
    Function.InjectiveOn fp.view sys.reachable →
    ∀ s, sys.reachable s → (sys.expand s).violations = []) :
  ResultSound sys (searchResult sys ctx look distinctCount h h_fin) := by
  unfold searchResult ; split
  · rename_i x v hf
    refine ⟨recoverTrace_isValid .., ?_⟩
    obtain ⟨rep, dep, hinv, hterm⟩ := h ; rw [hf] at hterm ; obtain ⟨s, hs, hv⟩ := hterm
    rw [recoverTrace_lastState sys hinv hs] ; exact hv
  · trivial
  · trivial
  · rename_i hf
    exact h_normal hf
  · rename_i h_none
    simp [h_none] at h_fin

end Lace
