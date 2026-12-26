import LassoTarget

open LassoTarget GenericLasso

namespace Submission

/-- 2 and 3 encode false and true. The result adds two for an idle edge. -/
def pack (s : model.State) : Word := if s.bit then 3 else 2

def unpack (w : Word) : Option (model.Label × model.State) :=
  some (if w.toNat < 4 then .toggle else .idle, ⟨w.toNat % 2 == 1⟩)

def next (k i : BitVec 64) : BitVec 64 :=
  if i = 0 then k ^^^ 1 else if i = 1 then k + 2 else 0

theorem implements : Implements model pack unpack next := by
  rintro ⟨b⟩
  have n : (model.successors ⟨b⟩).length = 2 := by cases b <;> rfl
  refine ⟨by rw [n]; decide, ?_⟩
  intro i
  by_cases first : i = 0#64
  · subst i; cases b <;> exact ⟨rfl, fun _ => rfl⟩
  by_cases second : i = 1#64
  · subst i; cases b <;> exact ⟨rfl, fun _ => rfl⟩
  have n0 : i.toNat ≠ 0 := fun h => first (BitVec.eq_of_toNat_eq h)
  have n1 : i.toNat ≠ 1 := fun h => second (BitVec.eq_of_toNat_eq h)
  have large : 2 ≤ i.toNat := by omega
  rw [List.getElem?_eq_none (by rw [n]; exact large)]
  simp [decode, next, first, second]

end Submission
