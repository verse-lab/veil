module

@[expose] public section

namespace Lace

/-- The result of expanding a state. -/
structure Expansion (κ σ ν : Type) where
  succs : List (κ × σ)
  /-- What is wrong with the state, including what is derived, such as a deadlock. A search stops
  if there is any, and reports the first. -/
  violations : List ν
deriving Repr, Inhabited

/-- What a search explores: states `σ`, transitions labelled by `κ`, and violations `ν` of the
frontend's own type. -/
structure System (σ κ ν : Type) where
  initStates : List σ
  expand : σ → Expansion κ σ ν

@[scoped grind]
inductive System.reachable (sys : System σ κ ν) : σ → Prop where
  | init : ∀ (s : σ), s ∈ sys.initStates → sys.reachable s
  | step : ∀ (s s' : σ) {l : κ}, sys.reachable s → (l, s') ∈ (sys.expand s).succs → sys.reachable s'

structure SearchOptions where
  /-- The initial states are at depth `0`. `none` means no bound. -/
  maxDepth : Option Nat := none
deriving Repr, Inhabited

end Lace
