module

public import Append

/-! The commit routine accepts the leader's log, the old committed log
and the match indices of the other servers. It tries indices from high to
low. Only the highest index with a quorum gets a term test. -/

@[expose] public section

namespace RaftCommit
open GenericLace.Native Std.ExtHashMap RaftPackets

abbrev word (n : Nat) : W := .ofNat 64 n

structure Data where
  role : W
  term : W
  previous : Nat
  servers : Nat
  peers : List Nat
  entries : List Entry
  old : List Entry

structure Addresses where
  peers : W
  entries : W
  old : W

structure Fits (d : Data) : Prop where
  previous : d.previous < 2 ^ 63
  servers : d.servers < 2 ^ 63
  count : 2 + 2 * d.peers.length < 2 ^ 63
  peers : ∀ k ∈ d.peers, k < 2 ^ 63
  entries : d.entries.length < 2 ^ 63
  old : d.old.length < 2 ^ 63

def votes (peers : List Nat) (i : Nat) : Nat :=
  (peers.filter (fun k => decide (i ≤ k))).length

def choose (d : Data) (k : Nat) : Nat :=
  match k with
  | 0 => d.previous
  | i + 1 =>
    if d.servers < 2 + 2 * votes d.peers (i+1) then
      if d.entries[i]?.map Prod.fst = some d.term then i+1 else d.previous
    else choose d i

def changed : List Entry → List Entry → Bool
  | [], _ => false
  | _::_, [] => true
  | a::as, b::bs => if a = b then changed as bs else true

def history (d : Data) (i : Nat) :=
  if 1 < i then d.entries.take i else []

/-- First return word: 0 disabled, 1 valid, 2 decrease, 3 assertion 10.
The second word is the new commit index. -/
def finish (d : Data) (i : Nat) : W × W :=
  if 1 < i ∧ d.entries.length < i then (3, word i)
  else if changed d.old (history d i) then (2, word i)
  else (1, word i)

def result (d : Data) : W × W :=
  if d.role = 2 then finish d (choose d d.entries.length) else (0, 0)

def position (p : W) (i : Nat) := p + word i * 16

def Peers (m : Mem 64) : W → List Nat → Prop
  | _, [] => True
  | p, n::ns => Cell p (word n) m ∧ Peers m (p+8) ns

def Entries (m : Mem 64) (p : W) (xs : List Entry) : Prop :=
  ∀ i (h : i < xs.length),
    Cell (position p i) xs[i].1 m ∧ Cell (position p i + 8) xs[i].2 m

/-- All views are read only. The two logs may share storage. -/
structure Read (m : Mem 64) (p : W) (a : Addresses) (d : Data) : Prop where
  role : Cell p d.role m
  term : Cell (p+8) d.term m
  previous : Cell (p+16) (word d.previous) m
  servers : Cell (p+24) (word d.servers) m
  peers : Cell (p+32) a.peers m
  count : Cell (p+40) (word d.peers.length) m
  base : Cell (p+48) a.entries m
  size : Cell (p+56) (word d.entries.length) m
  old : Cell (p+64) a.old m
  length : Cell (p+72) (word d.old.length) m
  indices : Peers m a.peers d.peers
  log : Entries m a.entries d.entries
  committed : Entries m a.old d.old

theorem choose_le (d : Data) (i : Nat) : choose d i = d.previous ∨ choose d i ≤ i := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [choose]
    split
    · split <;> simp
    · omega

theorem choose_fit (d : Data) (h : Fits d) : choose d d.entries.length < 2 ^ 63 := by
  rcases choose_le d d.entries.length with eq|lt
  · rw [eq]; exact h.previous
  · exact Nat.lt_of_le_of_lt lt h.entries

theorem position_succ (p : W) (i : Nat) :
    position p (i+1) = position p i + 16 := by
  simp [position, word, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

theorem Entries.cons {m : Mem 64} {p : W} {x : Entry} {xs : List Entry}
    (h : Entries m p (x::xs)) :
    Cell p x.1 m ∧ Cell (p+8) x.2 m ∧ Entries m (p+16) xs := by
  have z := h 0 (by simp)
  simp only [position, word, BitVec.zero_mul, BitVec.add_zero,
    List.getElem_cons_zero] at z
  refine ⟨z.1, z.2, ?_⟩
  intro i hi
  have eq : position p (i+1) = position (p+16) i := by
    rw [position_succ]
    rw [position, position, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm _ (16 : W)]
  have y := h (i+1) (by simp [hi])
  rw [eq] at y
  exact y

theorem Entries.take {m : Mem 64} {p : W} {xs : List Entry}
    (h : Entries m p xs) (i : Nat) : Entries m p (xs.take i) := by
  intro j hj
  rw [List.getElem_take]
  exact h _ _

theorem word_lt {x y : Nat} (hx : x < 2^63) (hy : y < 2^63) :
    word x < word y ↔ x < y := by
  rw [BitVec.lt_def, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem sign {x y : Nat} (hx : x < 2^63) (hy : y < 2^63) :
    (word x - word y).msb = true ↔ x < y := by
  rw [RaftAppend.compareWords, word_lt hx hy] <;> simp [word] <;> omega

theorem shifted {x y : Nat} (hx : x < 2^63) (hy : y < 2^63) :
    (word x - word y) >>> 63 ≠ 0 ↔ x < y := by
  rw [RaftAppend.shiftedCompare, word_lt hx hy] <;> simp [word] <;> omega

theorem more (x k : Nat) (xs : List Nat) :
    votes (x::xs) k = if x < k then votes xs k else votes xs k + 1 := by
  by_cases h : x < k <;> simp [votes, h, show (k ≤ x) ↔ ¬x < k by omega]

theorem length_le (xs : List Nat) (i : Nat) : votes xs i ≤ xs.length :=
  List.length_filter_le _ _

theorem shorter (xs ys : List Entry) (h : ys.length < xs.length) : changed xs ys = true := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [changed]
      split
      · exact ih _ (Nat.lt_of_succ_lt_succ h)
      · rfl

theorem empty_history (d : Data) (i : Nat) (small : i < 2) :
    finish d i = (if d.old.length = 0 then (1, word i) else (2, word i)) := by
  simp only [finish, history, show ¬ 1 < i by omega, false_and, ite_false]
  cases d.old <;> rfl

theorem shortened (d : Data) (i : Nat) (large : ¬ i < 2) (enough : ¬d.entries.length < i)
    (short : i < d.old.length) : finish d i = (2, word i) := by
  have h : (history d i).length < d.old.length := by
    simp only [history, ite_eq_left (show 1 < i by omega), List.length_take]
    omega
  simp only [finish, enough, and_false, ite_false, shorter _ _ h, ite_true]

end RaftCommit
