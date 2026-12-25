module

/-!
The visited bitmap in engine.c. Words outside the allocated extent can be
arbitrary. The proof covers index arithmetic and the successful update,
leaving allocation, loads and stores to a machine-code refinement.
-/

@[expose] public section

namespace GenericLace.Bitmap

abbrev Key := BitVec 32
abbrev Words := Nat → BitVec 64

def contains (words : Words) (k : Key) : Prop :=
  (words (k.toNat / 64)).getLsbD (k.toNat % 64) = true

def index (k : Key) := (k >>> 6).toNat
def offset (k : Key) := (k &&& 63).toNat
def mask (k : Key) := (1 : BitVec 64) <<< offset k

def test (words : Words) (k : Key) : Bool :=
  words (index k) &&& mask k != 0

def insert (words : Words) (k : Key) : Words :=
  fun i => if i = index k then words i ||| mask k else words i

private theorem index_eq (k : Key) : index k = k.toNat / 64 := by
  rw [index, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem offset_eq (k : Key) : offset k = k.toNat % 64 := by
  rw [offset, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod k.toNat 6

/-- For every in-range 32-bit key the word and shift are in bounds.
The branch tests prior membership. After successful discovery the seen
set is its union with {k}, so duplicates leave membership unchanged. -/
theorem discover (words : Words) (k : Key) {limit : Nat} (valid : k.toNat < limit) :
    index k < (limit + 63) / 64 ∧ offset k < 64 ∧
    (test words k = true ↔ contains words k) ∧
    ∀ q : Key, contains (insert words k) q ↔ contains words q ∨ q = k := by
  have off : offset k < 64 := by rw [offset_eq]; omega
  have ne : BitVec.twoPow 64 (offset k) ≠ 0 := by
    intro eq
    have := congrArg (fun w : BitVec 64 => w.getLsbD (offset k)) eq
    simp [off] at this
  have hit : test words k = true ↔ contains words k := by
    change (words (index k) &&& BitVec.twoPow 64 (offset k) != 0) = true ↔ _
    rw [BitVec.and_twoPow]
    unfold contains
    rw [← index_eq, ← offset_eq]
    split <;> simp_all
  refine ⟨by rw [index_eq]; omega, off, hit, ?_⟩
  intro q
  unfold insert
  have eq : q = k ↔ q.toNat / 64 = k.toNat / 64 ∧ q.toNat % 64 = k.toNat % 64 := by
    rw [← BitVec.toNat_inj]
    omega
  unfold contains
  simp only [eq, index_eq]
  split
  · rename_i same
    change ((words _ ||| BitVec.twoPow 64 (offset k)).getLsbD _ = true) ↔ _
    simp [same, offset_eq, Nat.mod_lt k.toNat (by decide : 0 < 64)]
    exact or_congr Iff.rfl eq_comm
  · rename_i diff
    simp [diff]

/-- A conditional store (inline C) and an unconditional OR (assembly)
produce exactly the same memory, including on an already visited key. -/
theorem duplicate (words : Words) (k : Key) (seen : test words k = true) :
    insert words k = words := by
  have old := (discover words k (Nat.lt_succ_self _)).2.2.1.mp seen
  unfold contains at old
  rw [← index_eq, ← offset_eq] at old
  funext i
  unfold insert
  split
  · subst i
    change words (index k) ||| BitVec.twoPow 64 (offset k) = _
    apply BitVec.eq_of_getLsbD_eq
    intro bit _
    by_cases h : offset k = bit
    · subst bit
      simp [old]
    · simp [h]
  · rfl

end GenericLace.Bitmap
