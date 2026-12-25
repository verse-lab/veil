module

public import Kraken.OmniSemantics

@[expose] public section

namespace LaceSpec.Binary

/-- Two universal postconditions hold along the same choice of each undefined value. -/
private theorem common_successor {D : Type} (e : Kraken.Effects D)
    {P Q : Kraken.MachineState D → Prop} (hp : e.All P) (hq : e.All Q) :
    ∃ t, P t ∧ Q t := by
  induction e with
  | done t => exact ⟨t, hp, hq⟩
  | @undefined _ ty _ ih =>
    let v := ty.from_hash 0
    exact ih v (hp v) (hq v)
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih =>
    exact ih () hp hq
  | _ => exact False.elim hp

/-- If the return address leaves the state unchanged, two return proofs starting
at the same machine state must agree on at least one final data state. -/
theorem common_return {D : Type} (step : Kraken.MachineState D → Kraken.Effects D)
    (ra : Int64) (stop : ∀ s : Kraken.MachineState D, s.pc = ra → ∀ post, (step s).All post → post s)
    (P Q : D → Prop) (s : Kraken.MachineState D)
    (hp : Eventually (fun s post => (step s).All post) (fun u => u.pc = ra ∧ P u.data) s)
    (hq : Eventually (fun s post => (step s).All post) (fun u => u.pc = ra ∧ Q u.data) s) :
    ∃ t, P t ∧ Q t := by
  induction hp with
  | done s hp =>
    induction hq with
    | done s hq => exact ⟨s.data, hp.2, hq.2⟩
    | step s _ hstep _ ih => exact ih s (stop s hp.1 _ hstep) hp
  | step s _ hstep _ ih =>
    cases hq with
    | done _ hq => exact ih s (stop s hq.1 _ hstep) (.done s hq)
    | step _ _ hstep' next =>
      obtain ⟨t, ht, ht'⟩ := common_successor (step s) hstep hstep'
      exact ih t ht (next t ht')

end LaceSpec.Binary
