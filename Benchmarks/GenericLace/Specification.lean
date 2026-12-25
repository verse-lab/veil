module

public import LaceSpec

/-!
The observable contract of the sequential checker. The model owner fixes
the machine call and its input format. The same return value must work for
every legal placement of the buffers at a given fuel budget.
-/

@[expose] public section

namespace GenericLace.Native
open LaceSpec

/-- Compare the actual return word with sequential Lace, before any replay. -/
def MatchesLace {ρ σ κ : Type} (m : Model ρ σ κ) (returns : Word → Nat → Prop) : Prop :=
  ∀ fuel : Word, ∃ code : Nat,
    returns fuel code ∧
    (code = 0 ↔ m.check fuel.toNat = none) ∧
    (code = 1 ↔ ∃ key reason trace picks,
      m.check fuel.toNat = some (.foundViolation key reason (some trace) picks)) ∧
    (∀ n, code = n + 2 ↔
      m.check fuel.toNat = some (.noViolationFound n .exploredAllReachableStates))

end GenericLace.Native
