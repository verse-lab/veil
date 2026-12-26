module

public import Commit

/-! A label cursor. The low three bits in the first result word hold
the next phase, 7 means the start of the network actions. -/

@[expose] public section

namespace RaftCursor
open GenericLace.Native
open RaftCommit (word)

structure Position where
  phase : Nat
  outer : Nat
  inner : Nat
  deriving DecidableEq, Repr

def valid (n : Nat) (c : Position) := c.phase < 7 ∧ c.outer < n ∧ c.inner < n

def advance (n : Nat) (c : Position) : Position :=
  if (c.phase = 2 ∨ c.phase = 3) ∧ c.inner + 1 ≠ n then
    ⟨c.phase,c.outer,c.inner+1⟩
  else if c.outer+1 = n then ⟨c.phase+1,0,0⟩
  else ⟨c.phase,c.outer+1,0⟩

def pack (c : Position) : W × W := ((word c.outer <<< 3) + word c.phase, word c.inner)

def unpack (pair : W × W) : Position :=
  let i := pair.1 >>> 3
  ⟨(pair.1 - (i <<< 3)).toNat,i.toNat,pair.2.toNat⟩

theorem packed {n : Nat} (c : Position) (bound : n < 2 ^ 61) (tag : c.phase < 8)
    (i : c.outer < n) (j : c.inner < n) : unpack (pack c) = c := by
  obtain ⟨t,a,b⟩ := c
  simp only at *
  have eq : ((word a <<< 3) + word t).toNat = a*8+t := by
    have low : a*8 < 2^64 := by omega
    have high : a*8+t < 2^64 := by omega
    simp [word, Nat.shiftLeft_eq, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt high,
      Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : t < 2^64)]
  have out : ((word a <<< 3) + word t) >>> 3 = word a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, eq, Nat.shiftRight_eq_div_pow]
    simp [word,Nat.mod_eq_of_lt (by omega : a < 2^64)]
    omega
  have cancel : (word a <<< 3) + word t - (word a <<< 3) = word t := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [unpack, pack, out, cancel]
  simp [word, Nat.mod_eq_of_lt (by omega : a < 2^64),
    Nat.mod_eq_of_lt (by omega : b < 2^64), Nat.mod_eq_of_lt (by omega : t < 2^64)]

theorem unpack_advance {n : Nat} (c : Position) (bound : n < 2 ^ 61)
    (h : valid n c) : unpack (pack (advance n c)) = advance n c := by
  obtain ⟨tag,i,j⟩ := h
  unfold advance
  split
  · rename_i h
    exact packed _ bound (by simp; omega) i (by simp; omega)
  · split <;> apply packed _ bound <;> simp <;> omega

end RaftCursor
