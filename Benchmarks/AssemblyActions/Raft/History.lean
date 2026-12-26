module

public import Commit

/-! Search a sorted dictionary of variable-length keys. A zero first
result means exact match. A one means insertion before a suffix of the
length returned in the other result word. -/

@[expose] public section

namespace RaftHistory
open GenericLace.Native Std.ExtHashMap
open RaftCommit (word)

abbrev Key := List Nat
abbrev Dictionary := List Key

def find (query : Key) : Dictionary → Bool × Nat
  | [] => (true,0)
  | x :: xs =>
    match compare query x with
    | .lt => (true,xs.length+1)
    | .eq => (false,xs.length+1)
    | .gt => find query xs

def answer (result : Bool × Nat) : W × W := (if result.1 then 1 else 0, word result.2)

def offset (p : W) (i : Nat) : W := p + (word i <<< 3)

def Fields (m : Mem 64) (p : W) (i : Nat) : Key → Prop
  | [] => True
  | x :: xs => Cell (offset p i) (word x) m ∧ Fields m p (i+1) xs

def Read (m : Mem 64) (p : W) : Dictionary → Prop
  | [] => True
  | x :: xs => ∃ a, Cell p a m ∧ Cell (p+8) (word x.length) m ∧ Fields m a 0 x ∧ Read m (p+16) xs

def Small (xs : Key) := ∀ x ∈ xs, x < 2 ^ 63

structure Fits (query : Key) (xs : Dictionary) : Prop where
  queryLength : query.length < 2 ^ 64
  queryWords : Small query
  count : xs.length < 2 ^ 64
  keys : ∀ x ∈ xs, x.length < 2 ^ 64 ∧ Small x

theorem suffix (query : Key) (xs : Dictionary) : (find query xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [find]
  | cons x xs ih =>
    rw [find]; split <;> simp <;> omega

end RaftHistory
