import Semantic
import Edge

/-!
Flip has a single initial state and a single deterministic successor.
The checker walks that trajectory in registers, testing the invariant
before executing each toggle. Its first violation is one edge from the
root, so two return registers carry the entire counterexample.
-/

namespace GenericLace.Fast
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

/-- Remaining fuel, previous key, current key. -/
def walk : Nat → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64
  | 0, _, _ => (0, 0)
  | n+1, previous, current =>
    if current = 16 then (previous, current)
    else walk n current (current ^^^ 24)

theorem fuel_succ_succ {fuel : BitVec 64} (h₀ : fuel ≠ 0) (h₁ : fuel ≠ 1) :
    fuel.toNat = fuel.toNat - 2 + 2 := by
  have : fuel.toNat ≠ 0 := fun h => h₀ (BitVec.eq_of_toNat_eq h)
  have : fuel.toNat ≠ 1 := fun h => h₁ (BitVec.eq_of_toNat_eq h)
  omega

/-- Validate the returned edge directly against the constrained model.
The initial state is admitted, the toggle succeeds and the destination
violates exactly `clear`. There is no failed assertion step. -/
private theorem valid_edge (fuel : BitVec 64) :
    Accepts Flip.assemblyModel 2 fuel (recoverEdge (8, 16)) := by
  let m := Flip.assemblyModel
  let sys := restrictSystemByStateConstraints m.system m.params m.theoryValue
  have root : ⟨false⟩ ∈ sys.initStates := List.Mem.head _
  have toggle : (Flip.Label.toggle, ⟨true⟩) ∈ (sys.tr m.theoryValue ⟨false⟩).successes :=
    List.Mem.head _
  have bad : ExhibitsViolation sys m.params ⟨true⟩ (.safetyFailure [`clear]) :=
    ⟨rfl, List.cons_ne_nil _ _⟩
  exact ⟨⟨⟨rfl, root, ⟨Transitions.mem_success_iff.mpr toggle, trivial⟩⟩, rfl, bad, rfl⟩,
    rfl, rfl⟩

theorem checks_flip {ret : BitVec 64 → BitVec 64 × BitVec 64 → Prop}
    (machine : ∀ fuel, ret fuel (walk fuel.toNat 0 8)) :
    Checks Flip.assemblyModel 2 recoverEdge ret := by
  intro fuel
  refine ⟨_, machine fuel, ?_⟩
  match h : fuel.toNat with
  | 0 | 1 =>
    change fuel < 2
    rw [BitVec.lt_def, h]
    decide
  | _ + 2 => exact valid_edge fuel

end GenericLace.Fast
