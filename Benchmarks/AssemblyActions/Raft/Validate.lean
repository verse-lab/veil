module

public import Commit

/-! One pass over the first two fields of each 64-byte Raft row. The
original TermBound permits three terms, so three flags suffice for the
complete leader check. A violation is tentative until the constraint has
been checked on every server. -/

@[expose] public section

namespace RaftValidate
open GenericLace.Native Std.ExtHashMap

structure Row where
  role : W
  term : W

abbrev Seen := W → Bool

def flag (b : Bool) : W := if b then 1 else 0

def insert (seen : Seen) (t : W) : Seen := fun u => if t = u then true else seen u

def valid (t : W) := t = 0 ∨ t = 1 ∨ t = 2
instance (t : W) : Decidable (valid t) := inferInstanceAs (Decidable (t = 0 ∨ t = 1 ∨ t = 2))

def scan (seen : Seen) (bad : Bool) : List Row → W
  | [] => flag bad
  | x :: xs =>
    if valid x.term then
      if x.role = 2 then scan (insert seen x.term) (bad || seen x.term) xs
      else scan seen bad xs
    else 2

def Read (m : Mem 64) (p : W) : List Row → Prop
  | [] => True
  | x :: xs => Cell p x.role m ∧ Cell (p + 8) x.term m ∧ Read m (p + 64) xs

def compatible (x y : Row) : Prop :=
  x.role = 2 → y.role = 2 → x.term ≠ y.term

theorem excluded (xs : List Row) (seen : Seen) (bad : Bool) :
    scan seen bad xs ≠ 2 ↔ ∀ x ∈ xs, valid x.term := by
  induction xs generalizing seen bad with
  | nil => cases bad <;> simp [scan, flag]
  | cons x xs ih =>
    rw [scan, List.forall_mem_cons]
    split
    · split <;> simp only [ih] <;> grind
    · simp_all

theorem accepted (xs : List Row) (seen : Seen) (bad : Bool) :
    scan seen bad xs = 0 ↔
      bad = false ∧ (∀ x ∈ xs, valid x.term) ∧
        (∀ x ∈ xs, x.role = 2 → seen x.term = false) ∧ xs.Pairwise compatible := by
  induction xs generalizing seen bad with
  | nil => cases bad <;> simp [scan, flag]
  | cons x xs ih =>
    rw [scan]
    simp only [List.forall_mem_cons, List.pairwise_cons, compatible]
    split
    · split <;> simp only [ih, Bool.or_eq_false_iff, insert] <;> grind
    · simp_all

end RaftValidate
