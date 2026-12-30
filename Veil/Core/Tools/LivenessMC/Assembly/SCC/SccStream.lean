module

public import Std

/-! An allocation-free rank verifier for a cursor-based edge stream.
The input functions are pure. The caller must expose a stable snapshot
of the rank and mask, and the same edge sequence for the duration of a
check. No traversal order or property-specific facts are assumed. -/

@[expose] public section

namespace GenericLasso.SCC.Stream

abbrev Read := UInt64 → UInt64
abbrev Next := UInt64 → UInt64 → UInt64

/-- Each slot reports a rank in the low 27 bits, and the marks missing
from the entire component in bits 27–30. Rank zero means unvisited. -/
@[inline] def rank (row : UInt64) := row &&& 0x7ffffff
@[inline] def missing (row : UInt64) := row &&& 0x78000000
@[inline] def target (edge : UInt64) := (edge &&& 0x7fffff8) >>> 3

@[inline] def acceptsEdge (read : Read) (capacity : Nat) (src e : UInt64) : Bool :=
  let y := target e
  if y == 0 || y.toNat >= capacity then false
  else
    let dst := read y
    rank dst != 0 &&
      (rank dst < rank src ||
       (rank dst == rank src && missing dst == missing src &&
        missing src != 0 && missing src &&& e == missing src))

@[specialize read next] def scan (read : Read) (next : Next) (capacity : Nat) (src key : UInt64)
    (index : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let e := next key index.toUInt64
    if e == 0 then true
    else if acceptsEdge read capacity src e then scan read next capacity src key (index+1) fuel
    else false

@[specialize read next] def allRows (read : Read) (next : Next) (capacity budget : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let src := read i.toUInt64
    if rank src == 0 || scan read next capacity src (i.toUInt64 <<< 3) 0 budget then
      allRows read next capacity budget i
    else false

@[inline] def active (read : Read) (capacity x : Nat) : Bool :=
  x != 0 && decide (x < capacity) && rank (read x.toUInt64) != 0

/-- The budget includes the zero terminator. Keys are nonzero vertex
indices times eight. The roots are indices, as are the arguments to read. -/
@[inline] def verify (read : Read) (next : Next) (capacity budget : Nat) (roots : List Nat) : Bool :=
  roots.all (active read capacity) && allRows read next capacity budget capacity

/-- Edges are exactly those returned before the first zero at the source. -/
def Emits (next : Next) (x : Nat) (e : UInt64) : Prop :=
  ∃ j : Nat, next (x.toUInt64 <<< 3) j.toUInt64 = e ∧ e ≠ 0 ∧
    ∀ i : Nat, i < j → next (x.toUInt64 <<< 3) i.toUInt64 ≠ 0

variable {read : Read} {next : Next} {capacity budget x : Nat} {e : UInt64}

private theorem scanned {src key : UInt64} {i j : Nat}
    (ok : scan read next capacity src key i budget = true)
    (le : i ≤ j) (edge : next key j.toUInt64 = e) (nz : e ≠ 0)
    (before : ∀ k : Nat, k < j → next key k.toUInt64 ≠ 0) :
    acceptsEdge read capacity src e = true := by
  induction budget generalizing i with
  | zero => contradiction
  | succ fuel ih =>
    simp only [scan, beq_iff_eq] at ok
    split at ok
    · rename_i h
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact (nz (edge.symm.trans h)).elim
      · exact (before _ lt h).elim
    split at ok
    · rename_i h
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · exact edge ▸ h
      · exact ih ok lt
    contradiction

private theorem visited {n : Nat} (ok : allRows read next capacity budget n = true)
    (lt : x < n) (nonzero : rank (read x.toUInt64) ≠ 0) :
    scan read next capacity (read x.toUInt64) (x.toUInt64 <<< 3) 0 budget = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allRows, Bool.or_eq_true, beq_iff_eq] at ok
    split at ok
    · rename_i h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | lt
      · exact h.resolve_left nonzero
      · exact ih ok lt
    contradiction

theorem edge_checked {roots : List Nat} (ok : verify read next capacity budget roots = true)
    (hx : active read capacity x = true) (he : Emits next x e) :
    let src := read x.toUInt64
    let dst := read (target e)
    active read capacity (target e).toNat = true ∧
      (rank dst < rank src ∨ (rank dst = rank src ∧ missing dst = missing src ∧
       missing src ≠ 0 ∧ missing src &&& e = missing src)) := by
  obtain ⟨j, edge, nz, before⟩ := he
  simp only [verify, Bool.and_eq_true] at ok
  simp only [active, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx
  have h := scanned (visited ok.2 hx.1.2 hx.2) (Nat.zero_le j) edge nz before
  simp only [acceptsEdge, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split at h
  · contradiction
  rename_i valid
  have yne : (target e).toNat ≠ 0 := by
    intro eq
    exact valid (.inl (UInt64.toNat_inj.mp eq))
  have small := Nat.lt_of_not_ge (fun ge => valid (.inr ge))
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  simp only [active, show (target e).toNat.toUInt64 = (target e) from UInt64.ofNat_toNat, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨⟨⟨yne, small⟩, h.1⟩, Or.imp id (fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩) h.2⟩

end GenericLasso.SCC.Stream
