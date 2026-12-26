module

public import Recovery

/-!
The observable contract of the sequential checker. The model owner fixes
the machine call and its input format. The same return value must work for
every legal placement of the buffers at a given fuel budget.
-/

@[expose] public section

namespace GenericLace.Native
open LaceSpec

variable {ρ σ κ : Type}

/-- The decoder has no fuel budget or search routine. On a violation it
follows the returned discovery log and reconstructs just that path. -/
def decode (m : Model ρ σ κ) (count : Nat) (out : Output) : m.Result :=
  if out.code = 0 then none
  else if out.code = 1 then recover m count out.marks out.bad
  else some (.noViolationFound (out.code - 2) .exploredAllReachableStates)

/-- All legal calls agree on the verdict, failing key and marker contents.
Decode exactly the result of sequential Lace, including all optional picks.
The register equivalences also rule out a spurious request for recovery. -/
def MatchesLace (m : Model ρ σ κ) (count : Nat) (returns : Word → Output → Prop) : Prop :=
  ∀ fuel : Word, ∃ out : Output,
    returns fuel out ∧
    decode m count out = m.check fuel.toNat ∧
    (out.code = 0 ↔ m.check fuel.toNat = none) ∧
    (out.code = 1 ↔ ∃ key reason trace picks,
      m.check fuel.toNat = some (.foundViolation key reason (some trace) picks)) ∧
    (∀ n, out.code = n + 2 ↔
      m.check fuel.toNat = some (.noViolationFound n .exploredAllReachableStates))

end GenericLace.Native
