module

public import Packets
import all Kraken.Separation

/-! A leader appends one pair of words to an existing log in a private
successor buffer. A blocked request preserves the buffer including its spare slot. -/

@[expose] public section

namespace RaftAppend
open GenericLace.Native Std.ExtHashMap RaftPackets

def append (xs : List Entry) (role term count limit : W) : W × List Entry :=
  if role = 2 ∧ count < limit then (count+1, xs ++ [(term,count)]) else (0, xs)

def after (base : W) (spare : Entry) (result : W × List Entry) : Mem 64 → Prop :=
  if result.1 = 0 then slots base (result.2 ++ [spare]) else slots base result.2

def position (base : W) (n : Nat) : W := base + (BitVec.ofNat 64 n <<< 4)

private theorem next (base : W) (n : Nat) : position base (n+1) = position (base+16) n := by
  simp only [position, BitVec.ofNat_add, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  change base + (BitVec.ofNat 64 n * 16 + (1 : W) * 16) = base + 16 + BitVec.ofNat 64 n * 16
  rw [show (1 : W) * 16 = 16 by decide, BitVec.add_comm _ (16 : W), BitVec.add_assoc]

private theorem split (base : W) (xs : List Entry) (x : Entry) :
    slots base (xs ++ [x]) = slots base xs ⋆ slots (position base xs.length) [x] := by
  induction xs generalizing base with
  | nil => simp [slots, position, emp_sep]
  | cons a xs ih =>
    conv => rhs; rw [slots]
    rw [List.cons_append, slots, ih, List.length_cons, next, sep_assoc, sep_assoc]

theorem store {base : W} {spare : Entry} {xs : List Entry} {R : Mem 64 → Prop}
    {m : Mem 64} (x : Entry) (h : (slots base (xs ++ [spare]) ⋆ R) m) :
    let p := position base xs.length
    Cell p spare.1 m ∧ Cell (p+8) spare.2 (write m p x.1) ∧
    (slots base (xs ++ [x]) ⋆ R) (put m p x) := by
  rw [split, sep_assoc, sep_comm_l, slots, slots, sep_emp, sep_assoc] at h
  have a := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ x.1.toInt
  rw [sep_comm_l] at a
  refine ⟨⟨_, h⟩, ⟨_, a⟩, ?_⟩
  rw [split, sep_assoc, sep_comm_l, slots, slots, sep_emp, sep_assoc, sep_comm_l]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨a, Int.toBytes_length _ _⟩ x.2.toInt

theorem increment {x y : W} (h : x < y) : x + 1 ≠ 0 := by
  intro eq
  have e := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, show (1 : W).toNat = 1 by rfl, show (0 : W).toNat = 0 by rfl,
    Nat.mod_eq_of_lt (by exact Nat.lt_of_le_of_lt (BitVec.lt_def.mp h) y.isLt)] at e
  omega

theorem compareWords (x y : W) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y).msb = true ↔ x < y := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_sub, BitVec.lt_def]
  omega

theorem shiftedCompare (x y : W) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y) >>> 63 ≠ 0 ↔ x < y := by
  rw [← compareWords _ _ hx hy]
  simp [← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]

end RaftAppend
