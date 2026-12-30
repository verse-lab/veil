module

public import Fifo
public import Kraken.SeparationMem
import all Kraken.Separation

/-!
A word FIFO and visited table in Kraken memory. Every key is a byte offset
from the table base. Separation prevents aliasing between any two markers,
between the markers and the queue, and with the caller's frame.
-/

@[expose] public section

namespace GenericLace.Native
open Std.ExtHashMap

abbrev wordAt (p v : W) : Mem 64 → Prop := Eq ((Int.toBytes 8 v.toInt).At p)

def wordsAt (p : W) : List W → Mem 64 → Prop
  | [] => emp
  | x :: xs => wordAt p x ⋆ wordsAt (p + 8) xs

/-- Each key owns a word containing zero or its first discovery record. -/
def visitedAt (base : W) (marks : Marks) : List W → Mem 64 → Prop
  | [] => emp
  | k :: ks => wordAt (base + k) (marks k) ⋆ visitedAt base marks ks

variable {base head k : W} {keys q : List W} {marks : Marks} {n : Nat}
  {R : Mem 64 → Prop} {m : Mem 64}

private theorem other_markers {w : W} (h : k ∉ keys) :
    visitedAt base (put marks k w) keys = visitedAt base marks keys := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [visitedAt, visitedAt, ih h.2]
    simp [put, Ne.symm h.1]

private theorem focus_marker (nd : keys.Nodup) (hk : k ∈ keys) (marks : Marks) (base w : W) :
    ∃ F, visitedAt base marks keys = wordAt (base + k) (marks k) ⋆ F ∧
      visitedAt base (put marks k w) keys = wordAt (base + k) w ⋆ F := by
  induction keys with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨notmem, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨visitedAt base marks xs, rfl, by rw [visitedAt, other_markers notmem]; simp [put]⟩
    · obtain ⟨F, eq, up⟩ := ih nd hk
      have ne : x ≠ k := fun he => notmem (he.symm ▸ hk)
      refine ⟨wordAt (base + x) (marks x) ⋆ F, ?_, ?_⟩
      · rw [visitedAt, eq, sep_comm_l]
      · rw [visitedAt, up, sep_comm_l]
        simp [put, ne]

def tailAddr (head : W) (q : List W) := head + BitVec.ofNat 64 (8 * q.length)

theorem tail_cons :
    tailAddr head (k :: q) = tailAddr (head + 8) q := by
  simp only [tailAddr, List.length_cons, Nat.mul_succ, BitVec.ofNat_add]
  rw [BitVec.add_comm _ (BitVec.ofNat 64 8), ← BitVec.add_assoc]
  rfl

theorem tail_push :
    tailAddr head (q ++ [k]) = tailAddr head q + 8 := by
  simp only [tailAddr, List.length_append, List.length_singleton, Nat.mul_succ,
    BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem words_push :
    wordsAt head (q ++ [k]) = wordsAt head q ⋆ wordAt (tailAddr head q) k := by
  induction q generalizing head with
  | nil => simp [wordsAt, tailAddr, emp_sep, sep_emp]
  | cons x xs ih =>
    rw [List.cons_append, wordsAt, wordsAt, ih, tail_cons, sep_assoc]

/-- The used prefix is retained so popping cannot discard memory, even
though the loop will no longer read those entries. Capacity counts free
slots beyond the live queue. The caller supplies zeroed spare slots. -/
def arena (base head : W) (capacity : Nat) (keys : List W) (marks : Marks) (queue : List W)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (start : W) (pre : List W), tailAddr start pre = head ∧
    (wordsAt head queue ⋆ (wordsAt (tailAddr head queue) (List.replicate capacity 0) ⋆
      (visitedAt base marks keys ⋆ (wordsAt start pre ⋆ R)))) m

theorem arena.pop (h : arena base head n keys marks (k :: q) R m) :
    (∃ F, (wordAt head k ⋆ F) m) ∧ arena base (head + 8) n keys marks q R m := by
  obtain ⟨start, pre, tail, mem⟩ := h
  rw [wordsAt, tail_cons, sep_assoc] at mem
  refine ⟨⟨_, mem⟩, start, pre ++ [k], by rw [tail_push, tail], ?_⟩
  rw [words_push, tail, sep_assoc]
  rw [sep_comm_l, sep_comm_l (wordAt head k), sep_comm_l (wordAt head k),
    sep_comm_l (wordAt head k)] at mem
  exact mem

theorem arena.read (h : arena base head n keys marks q R m)
    (nd : keys.Nodup) (hk : k ∈ keys) :
    ∃ F, (wordAt (base + k) (marks k) ⋆ F) m := by
  obtain ⟨start, pre, tail, mem⟩ := h
  obtain ⟨F, eq, -⟩ := focus_marker nd hk marks base 0
  rw [eq, sep_assoc (wordAt _ _), sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _)] at mem
  exact ⟨_, mem⟩

theorem arena.mark (h : arena base head n keys marks q R m)
    (nd : keys.Nodup) (hk : k ∈ keys) (w : W) :
    arena base head n keys (put marks k w) q R (m.storeInt (base + k) 8 w.toInt) := by
  obtain ⟨start, pre, tail, mem⟩ := h
  obtain ⟨F, eq, up⟩ := focus_marker nd hk marks base w
  refine ⟨start, pre, tail, ?_⟩
  rw [eq, sep_assoc (wordAt _ _), sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _)] at mem
  rw [up, sep_assoc (wordAt _ _), sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _)]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ _

theorem arena.push (h : arena base head (n + 1) keys marks q R m) (x : W) :
    (∃ F, (wordAt (head + BitVec.ofNat 64 (8 * q.length)) 0 ⋆ F) m) ∧
    arena base head n keys marks (q ++ [x]) R
      (m.storeInt (head + BitVec.ofNat 64 (8 * q.length)) 8 x.toInt) := by
  obtain ⟨start, pre, tail, mem⟩ := h
  rw [List.replicate_succ, wordsAt, sep_assoc (wordAt _ _), sep_comm_l] at mem
  refine ⟨⟨_, mem⟩, start, pre, tail, ?_⟩
  rw [words_push, tail_push, sep_assoc, sep_comm_l]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ _

private theorem words_append (head : W) (p q : List W) :
    wordsAt head (p ++ q) = wordsAt head p ⋆ wordsAt (tailAddr head p) q := by
  induction p generalizing head with
  | nil => simp [wordsAt, tailAddr, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, wordsAt, wordsAt, ih, tail_cons, sep_assoc]

/-- Move a caller frame across the arena boundary, without losing the used
portion of the FIFO. In particular this covers a return slot on the stack. -/
theorem arena.frame (base head : W) (n : Nat) (keys : List W) (marks : Marks) (q : List W)
    (R S : Mem 64 → Prop) :
    arena base head n keys marks q (R ⋆ S) = arena base head n keys marks q R ⋆ S := by
  funext m
  apply propext
  constructor
  · rintro ⟨start, pre, tail, mem⟩
    rw [← sep_assoc (wordsAt start pre), ← sep_assoc (visitedAt _ _ _),
      ← sep_assoc (wordsAt (tailAddr _ _) _), ← sep_assoc] at mem
    exact sep_mono (fun _ hm => ⟨start, pre, tail, hm⟩) (fun _ h => h) mem
  · rintro ⟨a, b, hu, hd, ⟨start, pre, tail, hm⟩, hs⟩
    refine ⟨start, pre, tail, ?_⟩
    rw [← sep_assoc (wordsAt start pre), ← sep_assoc (visitedAt _ _ _),
      ← sep_assoc (wordsAt (tailAddr _ _) _), ← sep_assoc]
    exact ⟨a, b, hu, hd, hm, hs⟩

theorem arena.extract (h : arena base head n keys marks q R m) :
    (arena base head n keys marks q emp ⋆ R) m := by
  rwa [← arena.frame, emp_sep]

end GenericLace.Native
