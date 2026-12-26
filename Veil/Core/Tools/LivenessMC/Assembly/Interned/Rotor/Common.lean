import LassoTarget

open LassoTarget GenericLasso

namespace Submission

/-- The low bits are phase and ready. Bit two reserves zero for the end of the row. -/
def pack (s : model.State) : Word :=
  4 + (if s.phase then 1 else 0) + (if s.ready then 2 else 0)

def unpack (w : Word) : Option (model.Label × model.State) :=
  some (.tick, ⟨w.getLsbD 0, w.getLsbD 1⟩)

def next (k i : Word) : Word := if i = 0 then k ^^^ 1 else 0

theorem implements : Implements model pack unpack next := by
  rintro ⟨phase, ready⟩
  have n : (model.successors ⟨phase, ready⟩).length = 1 := by
    cases phase <;> cases ready <;> rfl
  refine ⟨by rw [n]; decide, ?_⟩
  intro i
  by_cases first : i = 0#64
  · subst i
    cases phase <;> cases ready <;> exact ⟨rfl, fun _ => rfl⟩
  have large : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun eq => first (BitVec.eq_of_toNat_eq eq)
  rw [List.getElem?_eq_none (by rw [n]; exact large)]
  simp [decode, next, first]

end Submission
