module

public import Lace.Core.System

@[expose] public section

namespace Lace

/-- A record of a finite execution. With each state comes its position in the system, as the log of
a search has it: in `initStates`, or in the `succs` of the state before. -/
inductive Trace (σ κ : Type) where
  | init (idx : Nat) (state : σ)
  /-- `pre`, then a transition labelled `label` to `state`. -/
  | step (pre : Trace σ κ) (idx : Nat) (label : κ) (state : σ)
deriving Repr, Inhabited

namespace Trace

def lastState : Trace σ κ → σ
  | .init _ s | .step _ _ _ s => s

/-- The trace is an execution of `sys`: at each recorded position, `sys` gives that state, with that label. -/
def isValid (t : Trace σ κ) (sys : System σ κ ν) : Prop :=
  match t with
  | .init idx s => sys.initStates[idx]? = some s
  | .step pre idx l s => pre.isValid sys ∧ (sys.expand pre.lastState).succs[idx]? = some (l, s)

theorem isValid.reachable {sys : System σ κ ν} :
    ∀ {t : Trace σ κ}, t.isValid sys → sys.reachable t.lastState
  | .init .., h => .init _ (List.mem_of_getElem? h)
  | .step .., ⟨hpre, h⟩ => .step _ _ hpre.reachable (List.mem_of_getElem? h)

end Trace

attribute [scoped grind =] Trace.lastState Trace.isValid

/-- The converse of `Trace.isValid.reachable`. -/
theorem System.reachable.exists_trace {sys : System σ κ ν} {s : σ} :
    sys.reachable s → ∃ t : Trace σ κ, t.isValid sys ∧ t.lastState = s
  | .init _ h =>
    have ⟨i, h⟩ := List.getElem?_of_mem h
    ⟨.init i _, h, rfl⟩
  | .step _ _ hs h =>
    have ⟨t, ht, hlast⟩ := hs.exists_trace
    have ⟨i, h⟩ := List.getElem?_of_mem h
    ⟨.step t i _ _, ⟨ht, hlast ▸ h⟩, rfl⟩

end Lace
