module

public import Init

@[expose] public section

namespace KeptMarks

/-- Mark the high bit of each byte equal to 1. After xor, these are exactly the
bytes equal to 255. The addition cannot carry across a byte boundary. -/
def mask (x : BitVec 64) : BitVec 64 :=
  let y := x ^^^ 0xfefefefefefefefe
  ((y &&& 0x7f7f7f7f7f7f7f7f) + 0x0101010101010101) &&& y &&& 0x8080808080808080

/-- A slice of a sum is the sum of the slices if no carry enters it. -/
private theorem add_lane (x y : BitVec 64) (s : Nat) (hs : s + 8 ≤ 64)
    (hc : BitVec.carry s x y false = false) :
    (x + y).extractLsb' s 8 = x.extractLsb' s 8 + y.extractLsb' s 8 := by
  have carry (j : Nat) (hj : j < 8) :
      BitVec.carry (s + j) x y false =
        BitVec.carry j (x.extractLsb' s 8) (y.extractLsb' s 8) false := by
    induction j with
    | zero => simp [hc]
    | succ j ih =>
      have h : j < 8 := by omega
      rw [← Nat.add_assoc, BitVec.carry_succ, BitVec.carry_succ, ih h]
      simp [h]
  ext i hi
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_add (by omega), BitVec.getElem_add hi, carry i hi,
    BitVec.getElem_extractLsb', BitVec.getElem_extractLsb']

private theorem byte_ok : ∀ b : BitVec 8,
    (((b ^^^ 254) &&& 127) + 1) &&& (b ^^^ 254) &&& 128 =
      if b = 1 then 128 else 0 := by decide +kernel

/-- Lane zero is the least significant byte. The input need not be binary. -/
theorem mask_byte (x : BitVec 64) (i : Nat) (hi : i < 8) :
    (mask x).extractLsb' (8 * i) 8 =
      if x.extractLsb' (8 * i) 8 = 1 then 128 else 0 := by
  unfold mask
  dsimp only
  rw [BitVec.extractLsb'_and, BitVec.extractLsb'_and, add_lane _ _ _ (by omega)]
  · rw [BitVec.extractLsb'_and, BitVec.extractLsb'_xor]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with h|h|h|h|h|h|h|h <;> subst i <;> apply byte_ok
  · cases i with
    | zero => simp
    | succ j =>
      -- Both operands have zero in the preceding byte's high bit, so any carry stops there.
      have clear : ∀ k : Fin 7,
          (0x7f7f7f7f7f7f7f7f : BitVec 64).getLsbD (8 * k.val + 7) = false ∧
          (0x0101010101010101 : BitVec 64).getLsbD (8 * k.val + 7) = false := by decide
      have ⟨hl, hr⟩ := clear ⟨j, by omega⟩
      rw [show 8 * (j + 1) = (8 * j + 7) + 1 by omega, BitVec.carry_succ, BitVec.getLsbD_and, hl, hr]
      simp

/-- The same leaf can compare eight short tags for a visited-set lookup.
Matching lanes are candidates whose full keys still need to be compared. -/
theorem tag_candidates (tags probes : BitVec 64) (i : Nat) (hi : i < 8) :
    (mask (tags ^^^ probes ^^^ 0x0101010101010101)).extractLsb' (8 * i) 8 =
      if tags.extractLsb' (8 * i) 8 = probes.extractLsb' (8 * i) 8 then 128 else 0 := by
  have ones : ∀ k : Fin 8,
      (0x0101010101010101 : BitVec 64).extractLsb' (8 * k.val) 8 = 1 := by decide
  have cancel (a : BitVec 8) : (a ^^^ 1 = 1) ↔ a = 0#8 := by
    simpa only [BitVec.zero_xor] using (BitVec.xor_left_inj (x := a) (y := 0#8) 1)
  rw [mask_byte _ i hi, BitVec.extractLsb'_xor, BitVec.extractLsb'_xor, ones ⟨i, hi⟩]
  simp only [cancel, BitVec.xor_eq_zero_iff]

end KeptMarks
