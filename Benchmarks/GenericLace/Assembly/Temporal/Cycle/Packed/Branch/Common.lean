import LassoTarget
import Plugin

open LassoTarget GenericLasso.Packed GenericLasso.Fast GenericLace.Native

namespace Submission

def code (_ : Lean.Name) (s : model.State) : Vertex := if s.bit then 5 else 4

def view (x : W) : model.State := ⟨x.getLsbD 3⟩

/-- While the atom is false, index zero toggles the bit and index one idles. -/
def edges : Edges := fun x j =>
  if x &&& 8 ≠ 0 then 0 else if j = 0 then x ^^^ 8 else if j = 1 then x else 0

def next (x : W) : List W := if x &&& 8 ≠ 0 then [] else [x ^^^ 8, x]

theorem plugin : Plugin model code view next edges where
  finite := by
    refine ⟨[⟨false⟩, ⟨true⟩], ?_⟩
    rintro ⟨b⟩ _
    cases b <;> simp
  assumptions := rfl
  small := by change 1 < 2^24; decide
  indexed := by
    intro x j
    by_cases zero : j = 0
    · subst j
      unfold edges next
      split <;> rfl
    by_cases one : j = 1
    · subst j
      unfold edges next
      split <;> rfl
    have big : 2 ≤ j.toNat := by
      have n0 : j.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
      have n1 : j.toNat ≠ 1 := fun h => one (BitVec.eq_of_toNat_eq h)
      omega
    rw [edges, ite_eq_right zero, ite_eq_right one]
    rw [List.getElem?_eq_none (show (next x).length ≤ j.toNat by
      unfold next
      split <;> simp
      exact big)]
    simp
  properties := by
    intro p hp
    change p ∈ [model.properties[0]!] at hp
    obtain rfl := List.mem_singleton.mp hp
    refine ⟨0, rfl, rfl, ?_⟩
    rintro ⟨b⟩
    cases b <;> exact ⟨by decide, rfl, by decide, by decide +kernel⟩

end Submission
