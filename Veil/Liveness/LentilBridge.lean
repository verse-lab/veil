module

public import Lentil
public import Veil.Frontend.DSL.Action.Semantics.Definitions
public import Veil.Frontend.DSL.Infra.Simp

public section

namespace Veil.Liveness

universe u

variable {ρ σ l : Type}

@[enabledSimp ↓]
theorem enabled_bridging (tr : Transition ρ σ) (th : ρ) :
  (Enabled (tr th)) =tl= (⌜ tr.enabled th ⌝) := rfl

@[enabledSimp ↓]
theorem enabled_bridging' (tr : Transition ρ σ) (th : ρ) (st : σ) :
  Lentil.enabled (tr th) st = tr.enabled th st := rfl

/-- An action atom whose parameters are left open (`a ·`) is the relation
`fun s s' => ∃ x, a x s s'` (`Veil.elabTlfmlAction`). Its enabledness is that of some
instantiation, so the equations of `enabledSimp` for the action itself apply. -/
@[enabledSimp ↓]
theorem enabled_exists_param {α : Sort u} (a : α → σ → σ → Prop) (st : σ) :
    Lentil.enabled (fun s s' => ∃ x, a x s s') st = ∃ x, Lentil.enabled (a x) st := by
  simp only [Lentil.enabled]
  exact propext exists_comm

/- The enabledness of an action formula (`Lentil.action_of_pred`), as in `Enabled (a ∨ b)`, distributes over
`∨`, `∃` and leading guards, down to the enabledness of its actions, which the equations above simplify. -/
attribute [enabledSimp ↓] Lentil.enabled_action_of_pred_or' Lentil.enabled_action_of_pred_exists'
  Lentil.enabled_action_of_pred_state_pred_and' Lentil.enabled_action_of_pred_pure_pred_and'
  Lentil.action_of_pred_action_pred

end Veil.Liveness
