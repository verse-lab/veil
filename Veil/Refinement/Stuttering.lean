module

public import Veil.Refinement.TransitionSystem

@[expose] public section
namespace Veil.RelationalTransitionSystem

open CSLib

/-- Lamport's `[Next]_vars` on all state variables. Each edge either preserves
the entire state or performs one successful Veil action. -/
def stutteringLTS (sys : RelationalTransitionSystem ρ σ l) (th : ρ) : LTS σ Unit where
  Tr s _ t := Relation.ReflGen (sys.next th) s t

variable {c : RelationalTransitionSystem ρ σ l} {a : RelationalTransitionSystem ρ' σ' l'}
  {th : ρ} {th' : ρ'} {project : σ → σ'} {inv : σ → Prop}

/-- Match the real actions. CSLib's simulation obligation for explicit
stuttering then holds by reflexivity. -/
theorem simulation_of_stuttering_steps
    (step : ∀ s, inv s → ∀ label t, c.tr th s label t →
      inv t ∧ (project s = project t ∨ a.next th' (project s) (project t))) :
    LTS.IsSimulation (c.stutteringLTS th) (a.stutteringLTS th')
      (fun s u => inv s ∧ project s = u) := by
  rintro s _ ⟨hs, rfl⟩ event t h
  cases h with
  | refl => exact ⟨project s, .refl, hs, rfl⟩
  | single h =>
    obtain ⟨label, ht⟩ := h
    obtain ⟨hi, he | ha⟩ := step s hs label t ht
    · exact ⟨project t, he ▸ Relation.ReflGen.refl, hi, rfl⟩
    · exact ⟨project t, .single ha, hi, rfl⟩

/-- A functional forward simulation maps every initialized, possibly stuttering
infinite execution pointwise, including executions that eventually stop changing. -/
theorem map_stuttering_execution
    (initial : ∀ s, c.init th s → inv s ∧ a.init th' (project s))
    (sim : LTS.IsSimulation (c.stutteringLTS th) (a.stutteringLTS th')
      (fun s u => inv s ∧ project s = u))
    (ss : ωSequence σ) (labels : ωSequence Unit) (hi : c.init th (ss 0))
    (run : (c.stutteringLTS th).OmegaExecution ss labels) :
    a.init th' (project (ss 0)) ∧ (a.stutteringLTS th').OmegaExecution
      ⟨fun i => project (ss i)⟩ labels := by
  have matchStep (i : Nat) (h : inv (ss i)) :
      inv (ss (i+1)) ∧ (a.stutteringLTS th').Tr (project (ss i)) (labels i) (project (ss (i+1))) := by
    obtain ⟨_, ha, hj, rfl⟩ := sim ⟨h, rfl⟩ _ _ (run i)
    exact ⟨hj, ha⟩
  have holds (i : Nat) : inv (ss i) := by
    induction i with
    | zero => exact (initial _ hi).1
    | succ i ih => exact (matchStep i ih).1
  exact ⟨(initial _ hi).2, fun i => (matchStep i (holds i)).2⟩

end Veil.RelationalTransitionSystem
