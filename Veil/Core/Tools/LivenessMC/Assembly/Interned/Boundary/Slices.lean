module

public import Retained
public import Header
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary.Slices
open GenericLace.Native Lasso Lasso.InternNat Std.ExtHashMap Stack Scan

variable {σ : Type u}

/-- The two arenas are traversed in lockstep. Each edge occupies two
words in the first arena and one acceptance mask in the second. -/
def memory (ptr : σ → W) (edges labels : W) (ss : Array (Array σ))
    (os : Array (Array Nat)) (bits : List W) : Mem 64 → Prop :=
  packed ptr edges (buffer ss os 0) ⋆ wordsAt labels bits

/-- Number of edges before live position k. Empty rows contribute zero. -/
def offset (ss : Array (Array σ)) (os : Array (Array Nat)) (k : Nat) :=
  (buffer (ss.shrink k) (os.shrink k) 0).length

theorem packed_append (ptr : σ → W) (p : W) (xs ys : List (σ × Nat)) :
    packed ptr p (xs ++ ys) =
      packed ptr p xs ⋆ packed ptr (endAt p xs.length 16) ys := by
  induction xs generalizing p with
  | nil => simp [packed, endAt, emp_sep]
  | cons x xs ih =>
    obtain ⟨q, n⟩ := x
    rw [List.cons_append, packed, packed, ih, List.length_cons, endAt_succ,
      sep_assoc, sep_assoc]

theorem words_append (p : W) (xs ys : List W) :
    wordsAt p (xs ++ ys) = wordsAt p xs ⋆ wordsAt (endAt p xs.length 8) ys := by
  induction xs generalizing p with
  | nil => simp [wordsAt, endAt, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, wordsAt, wordsAt, ih, List.length_cons, endAt_succ, sep_assoc]

theorem words_split (p : W) (xs : List W) (n : Nat) (bound : n ≤ xs.length) :
    wordsAt p xs = wordsAt p (xs.take n) ⋆ wordsAt (endAt p n 8) (xs.drop n) := by
  have split := words_append p (xs.take n) (xs.drop n)
  rwa [List.take_append_drop, List.length_take_of_le bound] at split

theorem pair_count (ss : Array σ) (os : Array Nat) (k : Nat) :
    (pairs ss os k).length = ss.size - k := by
  induction k using pairs.induct (ss := ss) with
  | case1 i h ih =>
    rw [pairs, dite_eq_left h, List.length_cons, ih]
    omega
  | case2 i h =>
    rw [pairs, dite_eq_right h, List.length_nil]
    omega

private theorem prefix_pairs (ss : Array σ) (os : Array Nat) (j : Nat)
    (bound : j ≤ ss.size) (i : Nat) (le : i ≤ j) :
    ∃ xs, xs.length = j - i ∧ pairs ss os i = xs ++ pairs ss os j := by
  by_cases eq : i = j
  · subst i
    exact ⟨[], by simp, rfl⟩
  obtain ⟨xs, len, tail⟩ := prefix_pairs ss os j bound (i+1) (by omega)
  have read : i < ss.size := by omega
  refine ⟨(ss[i], os[i]?.getD 0) :: xs, by rw [List.length_cons, len]; omega, ?_⟩
  rw [pairs, dite_eq_left read, tail, List.cons_append]
termination_by j - i

theorem buffer_split (ss : Array (Array σ)) (os : Array (Array Nat)) (k : Nat)
    (sizes : os.size = ss.size) (bound : k ≤ ss.size) (i : Nat) (le : i ≤ k) :
    buffer ss os i =
      buffer (ss.shrink k) (os.shrink k) i ++ buffer ss os k := by
  by_cases eq : i = k
  · subst i
    rw [buffer.eq_def (ss.shrink k), dite_eq_right (by rw [Array.size_shrink]; omega), List.nil_append]
  have ix : i < ss.size := by omega
  have take : i < (ss.shrink k).size := by rw [Array.size_shrink]; omega
  have opts : i < (os.shrink k).size := by rw [Array.size_shrink]; omega
  rw [buffer, dite_eq_left ix, buffer.eq_def (ss.shrink k), dite_eq_left take,
    Array.getElem_shrink, Array.getElem?_eq_getElem opts, Array.getElem_shrink,
    Array.getElem?_eq_getElem (show i < os.size by omega), List.append_assoc,
    buffer_split ss os k sizes bound (i+1) (by omega)]
termination_by k - i

variable {ss : Array (Array σ)} {os : Array (Array Nat)} {k : Nat}

theorem count_split (sizes : os.size = ss.size) (bound : k ≤ ss.size) :
    (buffer ss os 0).length = offset ss os k + (buffer ss os k).length := by
  rw [buffer_split ss os k sizes bound 0 (Nat.zero_le _), List.length_append, offset]

theorem end_split (p stride : W) (sizes : os.size = ss.size) (bound : k ≤ ss.size) :
    endAt p (buffer ss os 0).length stride =
      endAt (endAt p (offset ss os k) stride) (buffer ss os k).length stride := by
  rw [count_split sizes bound, endAt, endAt, endAt, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

/-- Split at the saved SCC position. Reading this equality backwards
rejoins the same arrays. The left side of the separating conjunction
is exactly the prefix retained by Array.shrink on a pop. -/
theorem cut (ptr : σ → W) (edges labels : W) (bits : List W)
    (sizes : os.size = ss.size) (bound : k ≤ ss.size)
    (aligned : bits.length = (buffer ss os 0).length) :
    let n := offset ss os k
    memory ptr edges labels ss os bits =
      memory ptr edges labels (ss.shrink k) (os.shrink k) (bits.take n) ⋆
        (packed ptr (endAt edges n 16) (buffer ss os k) ⋆
          wordsAt (endAt labels n 8) (bits.drop n)) := by
  intro n
  have le : n ≤ bits.length := by
    rw [aligned, count_split sizes bound]
    exact Nat.le_add_right _ _
  rw [memory, memory, words_split labels bits n le, buffer_split ss os k sizes bound 0 (Nat.zero_le _),
    packed_append, sep_assoc, sep_assoc, sep_comm_l (packed ptr _ (buffer ss os k))]
  rfl

theorem labels_after_cut (bits : List W) (sizes : os.size = ss.size)
    (bound : k ≤ ss.size) (aligned : bits.length = (buffer ss os 0).length) :
    (bits.take (offset ss os k)).length = offset ss os k ∧
    (bits.drop (offset ss os k)).length = (buffer ss os k).length := by
  rw [List.length_take, List.length_drop, aligned, count_split sizes bound]
  omega

theorem edge (ptr : σ → W) (p : W) (xs : Array σ) (ys : Array Nat)
    (j : Nat) (read : j < xs.size) :
    ∃ F, packed ptr p (pairs xs ys 0) =
      wordAt (p + (BitVec.ofNat 64 j <<< 4)) (ptr xs[j]) ⋆ F := by
  obtain ⟨front, len, split⟩ := prefix_pairs xs ys j (Nat.le_of_lt read) 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at len
  rw [split, packed_append, len, pairs.eq_def xs ys j, dite_eq_left read, packed, sep_comm_l,
    BitVec.shiftLeft_eq_mul_twoPow]
  exact ⟨_, rfl⟩

theorem label (p : W) (xs : List W) (j : Nat) (read : j < xs.length) :
    ∃ F, wordsAt p xs = wordAt (p + (BitVec.ofNat 64 j <<< 3)) xs[j] ⋆ F := by
  rw [words_split p xs j (Nat.le_of_lt read), List.drop_eq_getElem_cons read, wordsAt, sep_comm_l,
    BitVec.shiftLeft_eq_mul_twoPow]
  exact ⟨_, rfl⟩

/-- Expose a whole row and its corresponding mark words, even when
the row is empty or the live suffix still contains other rows. -/
theorem row (ptr : σ → W) (edges labels : W) (bits : List W)
    (sizes : os.size = ss.size) (bound : k < ss.size)
    (aligned : bits.length = (buffer ss os 0).length) :
    let n := offset ss os k
    ∃ F, memory ptr edges labels ss os bits =
      (packed ptr (endAt edges n 16) (pairs ss[k] (os[k]?.getD #[]) 0) ⋆
       wordsAt (endAt labels n 8) ((bits.drop n).take ss[k].size)) ⋆ F := by
  intro n
  have count := (labels_after_cut bits sizes (Nat.le_of_lt bound) aligned).2
  rw [buffer, dite_eq_left bound, List.length_append, pair_count, Nat.sub_zero] at count
  have fit : ss[k].size ≤ (bits.drop n).length := by
    exact Nat.le.intro count.symm
  rw [cut ptr edges labels bits sizes (Nat.le_of_lt bound) aligned,
    buffer.eq_def ss os k, dite_eq_left bound, packed_append,
    words_split (endAt labels n 8) (bits.drop n) ss[k].size fit]
  have regroup (A B C D E : Mem 64 → Prop) :
      A ⋆ ((B ⋆ C) ⋆ (D ⋆ E)) = (B ⋆ D) ⋆ (A ⋆ (C ⋆ E)) := by ac_rfl
  rw [regroup]
  exact ⟨_, rfl⟩

def masks (f : Frame σ Nat) :=
  f.val.succMarks.toList.map (fun x => BitVec.ofNat 64 (marksToBitmask x))

/-- The state and mask belong to the same edge index. The returned
frame still owns the option bits and every other word in both arenas. -/
theorem selected (ptr : σ → W) (edges labels : W) (bits : List W) (f : Frame σ Nat)
    (sizes : os.size = ss.size) (bound : f.val.pos < ss.size)
    (aligned : bits.length = (buffer ss os 0).length)
    (keys : ss[f.val.pos] = f.val.succ)
    (marks : ((bits.drop (offset ss os f.val.pos)).take f.val.succ.size) = masks f)
    (read : f.val.idx < f.val.succ.size) :
    let n := offset ss os f.val.pos
    let j := BitVec.ofNat 64 f.val.idx
    let mark := f.val.succMarks[f.val.idx]'(by rw [f.property]; exact read)
    ∃ F, memory ptr edges labels ss os bits =
      wordAt (endAt edges n 16 + (j <<< 4)) (ptr f.val.succ[f.val.idx]) ⋆
        (wordAt (endAt labels n 8 + (j <<< 3)) (.ofNat 64 (marksToBitmask mark)) ⋆ F) := by
  intro n j mark
  obtain ⟨F, eq⟩ := row ptr edges labels bits sizes bound aligned
  rw [keys, marks] at eq
  have valid : f.val.idx < (masks f).length := by simpa [masks, f.property]
  obtain ⟨_, a⟩ := edge ptr (endAt edges n 16) f.val.succ (os[f.val.pos]?.getD #[]) _ read
  obtain ⟨_, b⟩ := label (endAt labels n 8) (masks f) _ valid
  have same : (masks f)[f.val.idx] = BitVec.ofNat 64 (marksToBitmask mark) := by
    simp [masks, mark]
  rw [eq, a, b, same, sep_assoc, sep_assoc, sep_assoc, sep_comm_l _ (wordAt _ _)]
  exact ⟨_, rfl⟩

/-- The cursor and lowlink pair are mutable, the remaining header words
read-only at dispatch. The outgoing edges and status table are separate. -/
def frameAt (frame pass edges labels size pos full idx low mask : W) : Mem 64 → Prop :=
  wordAt frame low ⋆ (wordAt (frame+8) mask ⋆
    (wordAt (frame+16) idx ⋆ (wordAt (frame+24) size ⋆
    (wordAt (frame+32) edges ⋆ (wordAt (frame+40) labels ⋆
    (wordAt (frame+64) pos ⋆ wordAt (pass+104) full))))))

variable {L : Type w} [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

set_option maxHeartbeats 1500000 in
/-- A nonterminal dispatch can borrow the target status and edge pair
from the actual arrays. The frame is independent of all three updated
words, so the very same equality puts them back after a skip or update. -/
theorem dispatch (cs : CompiledSpec σ L) (cr : Nat) (a : StreettAuxF σ)
    (f : Frame σ Nat) (low mask : Nat) (ptr : σ → W) (frame pass edges labels : W)
    (bits : List W) (keys : List σ) (nd : keys.Nodup)
    (sizes : os.size = ss.size) (bound : f.val.pos < ss.size)
    (aligned : bits.length = (buffer ss os 0).length)
    (rowKeys : ss[f.val.pos] = f.val.succ)
    (marks : ((bits.drop (offset ss os f.val.pos)).take f.val.succ.size) = masks f)
    (short : f.val.succ.size < 2 ^ 60) (read : f.val.idx < f.val.succ.size)
    (inside : f.val.succ[f.val.idx] ∈ keys) :
    let n := offset ss os f.val.pos
    let es := endAt edges n 16
    let ls := endAt labels n 8
    let i := Dispatch.input cs cr a f low mask (frame+16) es (ptr f.val.succ[f.val.idx])
    let mark := f.val.succMarks[f.val.idx]'(by rw [f.property]; exact read)
    ∃ F, ∀ idx low' mask',
      frameAt frame pass es ls i.size i.pos i.full idx low' mask' ⋆
        (memory ptr edges labels ss os bits ⋆
          statusAt ptr (status a.liveIndex a.dead) keys) =
      i.memory idx ⋆ (({i with low := low', mask := mask'} : Dispatch.Input).header
        frame pass ls (.ofNat 64 (marksToBitmask mark)) ⋆ F) := by
  intro n es ls i mark
  obtain ⟨arrays, arr⟩ := selected ptr edges labels bits f sizes bound aligned rowKeys marks read
  obtain ⟨table, stat, _⟩ := Stack.focus (f := status a.liveIndex a.dead)
    (g := status a.liveIndex a.dead) nd inside ptr (fun _ _ => rfl)
  have st : status a.liveIndex a.dead f.val.succ[f.val.idx] = i.status := by
    rw [status_code]
    change _ = Dispatch.tag (Dispatch.status cs cr a f)
    rw [Dispatch.status, dite_eq_left read]
    change _ = Dispatch.tag (liveStatusOfP a.liveIndex a.dead f.val.succ[f.val.idx])
    cases liveStatusOfP a.liveIndex a.dead f.val.succ[f.val.idx] <;> rfl
  have ne : i.idx ≠ i.size := by
    change BitVec.ofNat 64 f.val.idx ≠ BitVec.ofNat 64 f.val.succ.size
    simp [← BitVec.toNat_inj]
    omega
  refine ⟨arrays ⋆ table, ?_⟩
  intro idx low' mask'
  rw [arr, stat, st]
  simp only [frameAt, Dispatch.Input.memory, Dispatch.Input.header, ite_eq_right ne]
  simp only [i, Dispatch.input, mark, es, ls, n]
  rw [show frame + 16 + 8 = frame + 24 by rw [BitVec.add_assoc]; rfl]
  ac_rfl

end GenericLasso.Interned.Boundary.Slices
