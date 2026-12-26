module

public import OuterBranches

/-! Continuation ABI for branching. Codes 0–3 are terminal. Larger
codes request the next split in order. The count is unchanged if a
witness or fallback has been reported, or unsigned addition overflows. -/

@[expose] public section

namespace GenericLasso.Interned.Outer.Branch
open GenericLace.Native Lasso Lasso.InternNat

def advance (verdict total delta cursor stop : W) : W × W :=
  if verdict ≠ 0 then (verdict, total)
  else if total.uaddOverflow delta then (3, total)
  else (if cursor = stop then 0 else cursor + 1, delta + total)

theorem carry_msb (x y : W) :
    (((y ^^^ x) &&& (y ^^^ (y+x))) ^^^ x).msb ↔ x.uaddOverflow y := by
  simp only [BitVec.msb_xor, BitVec.msb_and, BitVec.uaddOverflow, decide_eq_true_eq]
  cases hx : x.msb <;> cases hy : y.msb <;> cases hs : (y+x).msb <;>
    simp only [BitVec.msb_eq_decide, BitVec.toNat_add, decide_eq_true_eq,
      decide_eq_false_iff_not] at hx hy hs <;> simp <;> omega

theorem carry (x y : W) :
    ((((y ^^^ x) &&& (y ^^^ (y+x))) ^^^ x) >>> 63 ≠ 0) ↔ x.uaddOverflow y := by
  rw [← carry_msb]
  generalize ((y ^^^ x) &&& (y ^^^ (y+x))) ^^^ x = w
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, show (0 : W).toNat = 0 from rfl,
    Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide, decide_eq_true_eq]
  omega

theorem equal (x y : W) : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    rw [← BitVec.sub_add_cancel x y, h]
    simp
  · rintro rfl
    exact BitVec.sub_self _

/-- Cursors are biased by three to leave the four terminal codes free. -/
theorem next {i n total delta : Nat} (valid : i ≤ n) (size : n + 3 < 2 ^ 64)
    (count : total + delta < 2 ^ 64) :
    advance 0 (.ofNat 64 total) (.ofNat 64 delta) (.ofNat 64 (i+3)) (.ofNat 64 (n+3)) =
      (if i = n then 0 else .ofNat 64 (i+4), .ofNat 64 (total+delta)) := by
  have safe : (BitVec.ofNat 64 total).uaddOverflow (.ofNat 64 delta) = false := by
    simp [BitVec.uaddOverflow, Nat.mod_eq_of_lt (by omega : total < 2^64),
      Nat.mod_eq_of_lt (by omega : delta < 2^64), count]
  have end_eq : BitVec.ofNat 64 (i+3) = .ofNat 64 (n+3) ↔ i = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt size, Nat.mod_eq_of_lt (by omega : i+3 < 2^64)]
    omega
  have bump : BitVec.ofNat 64 (i+3)+1 = .ofNat 64 (i+4) := by
    change _ = BitVec.ofNat 64 (i+3+1)
    rw [BitVec.ofNat_add (i+3)]
    rfl
  simp only [advance, ne_eq, not_true_eq_false, ite_false, safe, Bool.false_eq_true, end_eq, bump]
  rw [BitVec.ofNat_add total, BitVec.add_comm]

theorem stop {status : W} (nonempty : status ≠ 0) (total delta i n : W) :
    advance status total delta i n = (status, total) := by
  rw [advance, ite_eq_left nonempty]

end GenericLasso.Interned.Outer.Branch
