import LaceTarget

open LaceTarget GenericLace GenericLace.Native

namespace Submission

/-- Aligned byte offsets. Flipping the bit exchanges 8 and 16 by XOR with 24. -/
def pack (s : model.State) : W := if s.bit then 16 else 8
def keys : List W := [8, 16]

/-- At the violating state Lace stops before enumerating successors. -/
def rows : Rows := fun k => if k = 16 then none else some [k ^^^ 24]

theorem member : roots.map pack ⊆ keys := by
  change [8#64] ⊆ [8#64, 16#64]
  simp

theorem small : (roots.map pack).length < 2^24 := by
  change 1 < 2^24
  decide

theorem size : keys.length < 2^40 := by decide

theorem bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40 := by
  simp [keys]

theorem valid : Valid keys rows := by
  refine ⟨by decide, by decide, ?_, ?_, fun k hk => (bounds k hk).2⟩
  · simp [keys]
  · intro k hk xs h
    simp [keys] at hk
    rcases hk with rfl | rfl <;> simp [rows] at h
    subst xs
    simp [keys]

theorem implements : ImplementsRows model pack rows roots := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  -- The packed keys and Lace's default fingerprints distinguish the same states.
  · rintro ⟨x⟩ ⟨y⟩ _ _
    cases x <;> cases y <;> decide +kernel
  -- Compare the arithmetic row with the generated Veil code in both states.
  · rintro ⟨x⟩ _
    cases x <;> rfl

end Submission
