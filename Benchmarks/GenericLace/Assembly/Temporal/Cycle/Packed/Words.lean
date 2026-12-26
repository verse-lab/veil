module

public import Packed

@[expose] public section

namespace GenericLasso.Packed
open GenericLace.Native

private theorem asZero {w : Nat} : (0 : BitVec w) = 0#w := rfl

abbrev Vertex := BitVec 12
abbrev Mask := BitVec 4

/-- Only the proof needs a description of the entire key space. The native
checker addresses the marker for a key by its byte offset in a sparse arena. -/
def word (x z : BitVec 12) (m : BitVec 4) : BitVec (33+4+12+12+3) := 0#33 ++ m ++ z ++ x ++ 0#3

theorem word_nat (x z : BitVec 12) (m : BitVec 4) :
    (word x z m).toNat = m.toNat * 134217728 + z.toNat * 32768 + x.toNat * 8 := by
  simp only [word, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
  omega

@[simp] theorem current_word (x z : BitVec 12) (m : BitVec 4) :
    current (word x z m) = word x 0 0 := by
  change word x z m &&& word (BitVec.allOnes 12) 0 0 = _
  simp only [asZero, word, BitVec.and_append, BitVec.and_zero, BitVec.and_allOnes]

theorem saved_nat (x z : BitVec 12) (m : BitVec 4) :
    (saved (word x z m)).toNat = m.toNat * 32768 + z.toNat * 8 := by
  simp only [saved, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    word_nat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

@[simp] theorem saved_zero (x z : BitVec 12) (m : BitVec 4) :
    saved (word x z m) = 0 ↔ z = 0 ∧ m = 0 := by
  simp only [← BitVec.toNat_inj, saved_nat, asZero, BitVec.toNat_ofNat]
  omega

@[simp] theorem closed (x z : BitVec 12) (m : BitVec 4) :
    saved (word x z m) = current (word x z m) ↔ z = x ∧ m = 0 := by
  rw [current_word]
  simp only [← BitVec.toNat_inj, saved_nat, word_nat, asZero, BitVec.toNat_ofNat]
  omega

theorem save (x y : BitVec 12) (m : BitVec 4) :
    (word x 0 0 <<< 12) ||| word y 0 m = word y x m := by
  have shift : word x 0 0 <<< 12 = word 0 x 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, word_nat, word_nat, Nat.shiftLeft_eq]
    simp only [asZero, BitVec.toNat_ofNat]
    omega
  rw [shift]
  simp only [asZero, word, BitVec.or_append, BitVec.or_zero, BitVec.zero_or]

theorem advance (x y z : BitVec 12) (m n : BitVec 4) :
    (word x z m ||| 32760) &&& (word y 0 n ||| 134184960) = word y z (m &&& n) := by
  change (word x z m ||| word (BitVec.allOnes 12) 0 0) &&&
    (word y 0 n ||| word 0 (BitVec.allOnes 12) 0) = _
  simp only [asZero, word, BitVec.or_append, BitVec.or_zero, BitVec.or_allOnes,
    BitVec.and_append, BitVec.and_zero, BitVec.and_allOnes, BitVec.allOnes_and]

end GenericLasso.Packed
