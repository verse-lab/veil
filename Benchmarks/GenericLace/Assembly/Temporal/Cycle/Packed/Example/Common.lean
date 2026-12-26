import LassoTarget
import Plugin

open LassoTarget GenericLasso.Packed GenericLasso.Fast GenericLace.Native

namespace Submission

/-- Retain the whole system state. Bit 1 of the product vertex gives the
value of the requested property at the high phase. -/
def code (name : Lean.Name) (s : model.State) : Vertex :=
  4 + (if s.phase then 1 else 0) + (if name == `high || s.ready then 2 else 0) +
    (if s.ready then 8 else 0)

def view (x : W) : model.State := ⟨x.getLsbD 3, x.getLsbD 6⟩

def edges : Edges := fun x j =>
  if j ≠ 0 then 0 else if x &&& 24 = 24 then 0 else x ^^^ 8

def next (x : W) : List W := if x &&& 24 = 24 then [] else [x ^^^ 8]

theorem plugin : Plugin model code view next edges where
  finite := by
    let bits := [false, true]
    refine ⟨bits.flatMap (fun x => bits.map fun y => ⟨x, y⟩), ?_⟩
    rintro ⟨x, y⟩ _
    cases x <;> cases y <;> simp [bits]
  assumptions := rfl
  small := by change 2 < 2^24; decide
  indexed := by
    intro x j
    by_cases zero : j = 0
    · subst j
      unfold edges next
      rw [ite_eq_right (fun ne => ne rfl)]
      split <;> rfl
    have pos := Nat.pos_of_ne_zero (show j.toNat ≠ 0 from fun e => zero (BitVec.eq_of_toNat_eq e))
    rw [edges, ite_eq_left zero, List.getElem?_eq_none]
    · rfl
    unfold next
    split <;> simp; omega
  properties := by
    intro p hp
    change p ∈ [model.properties[0]!, model.properties[1]!] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨0, rfl, rfl, ?_⟩ <;> rintro ⟨b, r⟩
    all_goals cases b <;> cases r <;> exact ⟨by decide, rfl, by decide, by decide +kernel⟩

end Submission
