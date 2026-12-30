module

public import Rows

@[expose] public section

namespace PaxosNative
open GenericLace.Native (W Cell)

structure Member where
  key : W
  selected : Bool
  required : Bool

structure Query where
  rows : List Row
  members : List Member
  ballot : W
  value : W

/-- Two independent maxima. The second ignores replies giving a different
value. Equality with a positive first maximum witnesses a matching vote, even
if several acceptors reported conflicting values at that ballot. -/
structure Maxima where
  high : W
  matched : W

structure Tally extends Maxima where
  missing : Bool

def bit (x : Bool) : W := if x then 1 else 0

def ReadMembers (m : Mem 64) : W → List Member → Prop
  | _, [] => True
  | p, a :: as => Cell p a.key m ∧ Cell (p+8) (bit a.selected) m ∧
    Cell (p+16) (bit a.required) m ∧ ReadMembers m (p+24) as

def ReadQuery (m : Mem 64) (q p mp : W) (u : Query) : Prop :=
  Cell q p m ∧ Cell (q+8) (endAt p u.rows) m ∧ Cell (q+16) mp m ∧
  Cell (q+24) (.ofNat 64 u.members.length) m ∧ Cell (q+32) u.ballot m ∧
  Cell (q+40) u.value m ∧ ReadRows m p u.rows ∧ ReadMembers m mp u.members

def Query.Fits (u : Query) : Prop :=
  u.members.length < 2 ^ 64 ∧ u.rows.length * 40 < 2 ^ 64 ∧
  u.ballot.toNat < 2 ^ 63 ∧ ∀ x ∈ u.rows, x.prior.toNat < 2 ^ 63

def Maxima.Fits (r : Maxima) := r.high.toNat < 2^63 ∧ r.matched.toNat < 2^63

def reports (b a : W) (x : Row) : Bool :=
  x.tag == 3 && x.bal == b && x.acc == a

def update (b v a : W) (x : Row) (t : Tally) : Tally :=
  if reports b a x then
    ⟨⟨max t.high x.prior, if x.value = v then max t.matched x.prior else t.matched⟩, false⟩
  else t

def gather (b v a : W) : List Row → Tally → Tally
  | [], t => t
  | x :: xs, t => gather b v a xs (update b v a x t)

def collect (u : Query) (a : Member) (r : Maxima) : Tally :=
  if a.selected then gather u.ballot u.value a.key u.rows ⟨r, a.required⟩
  else ⟨r, a.required⟩

def permits (b : W) (r : Maxima) : W :=
  if r.high = 0 ∨ (r.high = r.matched ∧ r.high < b) then 1 else 0

def tally (u : Query) : List Member → Maxima → W
  | [], r => permits u.ballot r
  | a :: as, r =>
    let t := collect u a r
    if t.missing then 0 else tally u as t.toMaxima

def allowed (u : Query) := tally u u.members ⟨0, 0⟩

theorem max_rule (x y : W) : max x y = if y < x then x else y := by
  simp only [BitVec.max_def, BitVec.le_def, BitVec.lt_def]
  split <;> split <;> first | rfl | omega

private theorem max_fit {x y : W} (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (max x y).toNat < 2^63 := by
  rw [max_rule]
  split <;> assumption

theorem update_fit {x : Row} {t : Tally} (b v a : W) (hx : x.prior.toNat < 2^63)
    (ht : t.toMaxima.Fits) : (update b v a x t).toMaxima.Fits := by
  rw [update]
  split
  · refine ⟨max_fit ht.1 hx, ?_⟩
    dsimp only
    split
    · exact max_fit ht.2 hx
    · exact ht.2
  · exact ht

theorem collect_fit {u : Query} {r : Maxima} (a : Member) (hu : u.Fits)
    (hr : r.Fits) : (collect u a r).toMaxima.Fits := by
  have aux (xs : List Row) (t : Tally) (ht : t.toMaxima.Fits)
      (hx : ∀ x ∈ xs, x.prior.toNat < 2^63) :
      (gather u.ballot u.value a.key xs t).toMaxima.Fits := by
    induction xs generalizing t with
    | nil => exact ht
    | cons x xs ih =>
      obtain ⟨h, hx⟩ := List.forall_mem_cons.mp hx
      exact ih _ (update_fit _ _ _ h ht) hx
  rw [collect]
  split
  · exact aux _ _ hr hu.2.2.2
  · exact hr

theorem before_end (p : W) (x : Row) (xs : List Row) (fit : (x :: xs).length * 40 < 2^64) :
    p ≠ endAt p (x :: xs) := by
  intro h
  change p = p + BitVec.ofNat 64 (x :: xs).length * BitVec.ofNat 64 40 at h
  rw [← BitVec.ofNat_mul, BitVec.add_comm] at h
  have diff := congrArg (· - p) h
  rw [BitVec.sub_self, BitVec.add_sub_cancel] at diff
  have eq := congrArg BitVec.toNat diff
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at eq
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos xs.length) (show 0 < 40 by decide)) eq.symm

end PaxosNative
