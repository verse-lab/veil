module

public import Driver
import all Kraken.Separation

@[expose] public section

namespace PaxosNative
open GenericLace.Native Std.ExtHashMap

/-- Raw messages and emitted transitions have the same representation. A
transition represents the successor as an insertion plus any acceptor writes. -/
structure Row where
  tag : W
  bal : W
  acc : W
  prior : W
  value : W

/-- One acceptor and the values in its three maps. -/
structure Slot where
  acc : W
  maximum : W
  prior : W
  value : W

def rowAt (p : W) (x : Row) : Mem 64 → Prop :=
  wordAt p x.tag ⋆ (wordAt (p+8) x.bal ⋆ (wordAt (p+16) x.acc ⋆
    (wordAt (p+24) x.prior ⋆ wordAt (p+32) x.value)))

def slotAt (p : W) (x : Slot) : Mem 64 → Prop :=
  wordAt p x.acc ⋆ (wordAt (p+8) x.maximum ⋆
    (wordAt (p+16) x.prior ⋆ wordAt (p+24) x.value))

def rowsAt : W → List Row → Mem 64 → Prop
  | _, [] => emp
  | p, x :: xs => rowAt p x ⋆ rowsAt (p+40) xs

def endAt (dst : W) (xs : List Row) := dst + BitVec.ofNat 64 xs.length * 40

theorem endAt_cons (dst : W) (x : Row) (xs : List Row) :
    endAt dst (x :: xs) = endAt (dst+40) xs := by
  simp [endAt, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc, BitVec.add_comm]

def ReadRow (p : W) (x : Row) (m : Mem 64) : Prop :=
  Cell p x.tag m ∧ Cell (p+8) x.bal m ∧ Cell (p+16) x.acc m ∧
  Cell (p+24) x.prior m ∧ Cell (p+32) x.value m

def ReadSlot (p : W) (x : Slot) (m : Mem 64) : Prop :=
  Cell p x.acc m ∧ Cell (p+8) x.maximum m ∧ Cell (p+16) x.prior m ∧ Cell (p+24) x.value m

def put (p : W) (y : Row) (m : Mem 64) : Mem 64 :=
  write (write (write (write (write m p y.tag) (p+8) y.bal) (p+16) y.acc)
    (p+24) y.prior) (p+32) y.value

def Writable (p : W) (y : Row) (m : Mem 64) : Prop :=
  let m₁ := write m p y.tag
  let m₂ := write m₁ (p+8) y.bal
  let m₃ := write m₂ (p+16) y.acc
  let m₄ := write m₃ (p+24) y.prior
  ∃ x : Row, Cell p x.tag m ∧ Cell (p+8) x.bal m₁ ∧ Cell (p+16) x.acc m₂ ∧
    Cell (p+24) x.prior m₃ ∧ Cell (p+32) x.value m₄

variable {p dst ptr : W} {x : Row} {s : Slot} {m : Mem 64} {R : Mem 64 → Prop}

theorem read_row (h : (rowAt p x ⋆ R) m) : ReadRow p x m := by
  simp only [rowAt, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _)] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+24) _), sep_comm_l _ (wordAt (p+24) _),
    sep_comm_l _ (wordAt (p+24) _)] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+32) _), sep_comm_l _ (wordAt (p+32) _),
    sep_comm_l _ (wordAt (p+32) _), sep_comm_l _ (wordAt (p+32) _)] at h
  exact ⟨_, h⟩

theorem read_slot (h : (slotAt p s ⋆ R) m) : ReadSlot p s m := by
  simp only [slotAt, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _)] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+24) _), sep_comm_l _ (wordAt (p+24) _),
    sep_comm_l _ (wordAt (p+24) _)] at h
  exact ⟨_, h⟩

theorem write_row (y : Row) (h : (rowAt p x ⋆ R) m) :
    Writable p y m ∧ (rowAt p y ⋆ R) (put p y m) := by
  simp only [Writable, rowAt, sep_assoc] at h ⊢
  have a := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ y.tag.toInt
  rw [sep_comm_l] at a
  have b := Mem.storeInt_sep _ 8 _ _ _ ⟨a, Int.toBytes_length _ _⟩ y.bal.toInt
  rw [sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _)] at b
  have c := Mem.storeInt_sep _ 8 _ _ _ ⟨b, Int.toBytes_length _ _⟩ y.acc.toInt
  rw [sep_comm_l _ (wordAt (p+24) _), sep_comm_l _ (wordAt (p+24) _),
    sep_comm_l _ (wordAt (p+24) _)] at c
  have d := Mem.storeInt_sep _ 8 _ _ _ ⟨c, Int.toBytes_length _ _⟩ y.prior.toInt
  rw [sep_comm_l _ (wordAt (p+32) _), sep_comm_l _ (wordAt (p+32) _),
    sep_comm_l _ (wordAt (p+32) _), sep_comm_l _ (wordAt (p+32) _)] at d
  refine ⟨⟨x, ⟨_,h⟩, ⟨_,a⟩, ⟨_,b⟩, ⟨_,c⟩, ⟨_,d⟩⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+8) _),
    sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _),
    sep_comm_l _ (wordAt (p+24) _), sep_comm_l _ (wordAt (p+24) _),
    sep_comm_l _ (wordAt (p+24) _), sep_comm_l _ (wordAt (p+32) _),
    sep_comm_l _ (wordAt (p+32) _), sep_comm_l _ (wordAt (p+32) _),
    sep_comm_l _ (wordAt (p+32) _)]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨d, Int.toBytes_length _ _⟩ _

theorem compareWords (x y : W) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y).msb = true ↔ x < y := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_sub, BitVec.lt_def]
  omega

theorem shiftedCompare (x y : W) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (x - y) >>> 63 ≠ 0 ↔ x < y := by
  rw [← compareWords _ _ hx hy]
  simp [← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]

theorem length_ne (n : Nat) (h : n + 1 < 2^64) : BitVec.ofNat 64 (n + 1) ≠ 0 := by
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt h]

theorem pred (n : Nat) : BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ 1

def ReadRows (m : Mem 64) : W → List Row → Prop
  | _, [] => True
  | p, x :: xs => ReadRow p x m ∧ ReadRows m (p+40) xs

theorem read_rows {xs : List Row} (h : (rowsAt p xs ⋆ R) m) : ReadRows m p xs := by
  induction xs generalizing p R with
  | nil => trivial
  | cons x xs ih =>
    rw [rowsAt, sep_assoc] at h
    refine ⟨read_row h, ?_⟩
    rw [sep_comm_l] at h
    exact ih h

def existsRequest (tag b : W) (xs : List Row) : Bool :=
  xs.any fun x => x.tag == tag && x.bal == b

def request (tag b v : W) (xs : List Row) : List Row :=
  if b = 0 ∨ existsRequest tag b xs then [] else [⟨tag, b, 0, 0, v⟩]

end PaxosNative
