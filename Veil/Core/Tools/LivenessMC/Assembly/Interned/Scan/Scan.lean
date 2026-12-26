module

public import Driver

@[expose] public section

namespace GenericLasso.Interned.Scan
open GenericLace.Native Std.ExtHashMap

/-- A retained successor refers to a live-index cell. A cleared cell has
value zero. Live position j is stored as j + 1. -/
structure Edge where
  position : Nat
  bits : Nat

def fold (lower : Nat) : List Edge → Nat → Nat → Nat × Nat
  | [], alive, raw => (alive, raw)
  | e :: es, alive, raw =>
    if e.position < lower then fold lower es alive raw
    else fold lower es (alive &&& e.bits) (raw ||| e.bits)

/-- Each record is two words. The first is a pointer, so positions are
read as they stand when the component closes, even for back edges. -/
def Status (position : Nat) (v : W) : Prop :=
  position < 2 ^ 63 ∧ (v = BitVec.ofNat 64 position ∨ position = 0 ∧ v = -1)

def Readable (m : Mem 64) : W → List Edge → Prop
  | _, [] => True
  | p, e :: es => ∃ q v, Cell p q m ∧ Cell (p + 8) (.ofNat 64 e.bits) m ∧
      Cell q v m ∧ Status e.position v ∧ e.bits < 2^64 ∧
      Readable m (p + 16) es

theorem sign {pos lo : Nat} {v : W} (hp : Status pos v) (hl : 0 < lo ∧ lo < 2^63) :
    (v - BitVec.ofNat 64 lo).msb = true ↔ pos < lo := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rcases hp with ⟨fit, rfl | ⟨rfl, rfl⟩⟩
  · rw [BitVec.toNat_ofNat]; omega
  · change _ ≤ 2 * ((2 ^ 64 - lo % 2 ^ 64 + 18446744073709551615) % 2 ^ 64) ↔ _
    omega

theorem shifted {pos lo : Nat} {v : W} (hp : Status pos v) (hl : 0 < lo ∧ lo < 2^63) :
    (v - BitVec.ofNat 64 lo) >>> 63 ≠ 0 ↔ pos < lo := by
  rw [← sign hp hl]
  simp [← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]

theorem bounds {lower a b : Nat} {es : List Edge} {m : Mem 64} {p : W}
    (mem : Readable m p es) (ha : a < 2^64) (hb : b < 2^64) :
    (fold lower es a b).1 < 2^64 ∧ (fold lower es a b).2 < 2^64 := by
  induction es generalizing p a b with
  | nil => exact ⟨ha, hb⟩
  | cons e es ih =>
    rcases mem with ⟨_, _, _, _, _, _, small, rest⟩
    rw [fold]
    split
    · exact ih rest ha hb
    · exact ih rest (Nat.lt_of_le_of_lt Nat.and_le_left ha) (Nat.or_lt_two_pow hb small)

theorem length_ne (n : Nat) (h : n + 1 < 2^64) :
    BitVec.ofNat 64 (n + 1) ≠ 0 := by
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt h]

theorem pred (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ 1

end GenericLasso.Interned.Scan
