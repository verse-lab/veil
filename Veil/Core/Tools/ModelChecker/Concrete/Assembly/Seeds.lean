module

public import Arena
import all Arena
import all Kraken.Separation

/-!
The initial keys are read left to right, including any repeats. As in
Lace's sequential initial log, a first occurrence goes at the front of
the queue. The prefix before the initial head has room for every root.
Any unused prefix remains owned when the ordinary search starts.
-/

@[expose] public section

namespace GenericLace.Native
open Std.ExtHashMap

/-- Zeroed slots immediately before the current queue head. -/
def prefixAt (head : W) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => wordAt (head - 8) 0 ⋆ prefixAt (head - 8) n

private theorem prefixAt.asWords (head : W) (n : Nat) :
    ∃ (start : W) (pre : List W), tailAddr start pre = head ∧
      prefixAt head n = wordsAt start pre := by
  induction n generalizing head with
  | zero => exact ⟨head, [], by simp [tailAddr], rfl⟩
  | succ n ih =>
    obtain ⟨start, pre, tail, mem⟩ := ih (head - 8)
    refine ⟨start, pre ++ [0], ?_, ?_⟩
    · rw [tail_push, tail, BitVec.sub_add_cancel]
    · rw [prefixAt, words_push, tail, mem, sep_comm]

/-- `ptr` always points to the original input array. `pre` counts all
already-read entries. `seen` contains just the distinct keys in dequeue
order. A fresh key stores the remaining input length, including itself,
so its original position is recoverable even when keys repeat. -/
def SeedMem (base head ptr : W) (keys : List W) (marks : Marks) (seen pre rest : List W)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  seen.length ≤ pre.length ∧
    (visitedAt base marks keys ⋆
      (prefixAt head (pre.length + rest.length - seen.length) ⋆
        (wordsAt head seen ⋆
          (wordsAt (tailAddr head seen) (List.replicate keys.length 0) ⋆
            (wordsAt ptr (pre ++ rest) ⋆ R))))) m

abbrev InputsMem (base head ptr : W) (keys roots : List W) (R : Mem 64 → Prop) :=
  SeedMem base head ptr keys blank [] [] roots R

variable {base head ptr k : W} {marks : Marks} {keys seen pre rest : List W}
  {R : Mem 64 → Prop} {m : Mem 64}

theorem SeedMem.read (h : SeedMem base head ptr keys marks seen pre (k :: rest) R m)
    (nd : keys.Nodup) (hk : k ∈ keys) :
    (∃ F, (wordAt (tailAddr ptr pre) k ⋆ F) m) ∧
      (∃ F, (wordAt (base + k) (marks k) ⋆ F) m) := by
  obtain ⟨_, mem⟩ := h
  constructor
  · rw [words_append, wordsAt, sep_assoc, sep_assoc,
        sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _),
        sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _)] at mem
    exact ⟨_, mem⟩
  · obtain ⟨_, eq, _⟩ := focus_marker nd hk marks base 0
    rw [eq, sep_assoc] at mem
    exact ⟨_, mem⟩

theorem SeedMem.duplicate (h : SeedMem base head ptr keys marks seen pre (k :: rest) R m) :
    SeedMem base head ptr keys marks seen (pre ++ [k]) rest R m := by
  obtain ⟨le, mem⟩ := h
  refine ⟨by simp; omega, ?_⟩
  rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
    show pre.length + 1 + rest.length = pre.length + (k :: rest).length by simp; omega]
  exact mem

theorem SeedMem.fresh (h : SeedMem base head ptr keys marks seen pre (k :: rest) R m)
    (nd : keys.Nodup) (hk : k ∈ keys) (w : W) :
    (∃ F, (wordAt (head - 8) 0 ⋆ F) (m.storeInt (base + k) 8 w.toInt)) ∧
      SeedMem base (head - 8) ptr keys (put marks k w) (k :: seen) (pre ++ [k]) rest R
        ((m.storeInt (base + k) 8 w.toInt).storeInt (head - 8) 8 k.toInt) := by
  obtain ⟨le, mem⟩ := h
  obtain ⟨_, eq, up⟩ := focus_marker nd hk marks base w
  rw [eq, sep_assoc] at mem
  have marked := Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ w.toInt
  rw [← sep_assoc, ← up,
    show pre.length + (k :: rest).length - seen.length =
      (pre.length + rest.length - seen.length) + 1 by simp; omega,
    prefixAt, sep_assoc (wordAt _ _), sep_comm_l] at marked
  refine ⟨⟨_, marked⟩, by simp; omega, ?_⟩
  rw [List.append_assoc, List.singleton_append,
    show (pre ++ [k]).length + rest.length - (k :: seen).length =
      pre.length + rest.length - seen.length by simp; omega,
    tail_cons, wordsAt, BitVec.sub_add_cancel,
    sep_assoc (wordAt _ _), sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _)]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨marked, Int.toBytes_length _ _⟩ _

theorem SeedMem.finish (h : SeedMem base head ptr keys marks seen pre [] R m) :
    arena base head keys.length keys marks seen (wordsAt ptr pre ⋆ R) m := by
  obtain ⟨_, mem⟩ := h
  obtain ⟨start, old, tail, asWords⟩ := prefixAt.asWords head (pre.length + [].length - seen.length)
  refine ⟨start, old, tail, ?_⟩
  rw [List.append_nil, asWords, sep_comm_l (wordsAt start old), sep_comm_l,
    sep_comm_l (wordsAt start old), sep_comm_l (visitedAt _ _ _)] at mem
  exact mem

theorem InputsMem.eq (base head ptr : W) (keys roots : List W) (R : Mem 64 → Prop) :
    InputsMem base head ptr keys roots R =
      visitedAt base blank keys ⋆ (prefixAt head roots.length ⋆
        (wordsAt head (List.replicate keys.length 0) ⋆ (wordsAt ptr roots ⋆ R))) := by
  funext m
  simp [InputsMem, SeedMem, tailAddr, wordsAt, emp_sep]

theorem InputsMem.frame (base head ptr : W) (keys roots : List W) (R S : Mem 64 → Prop) :
    InputsMem base head ptr keys roots (R ⋆ S) = InputsMem base head ptr keys roots R ⋆ S := by
  simp only [InputsMem.eq, ← sep_assoc]

theorem InputsMem.extract {roots : List W} (h : InputsMem base head ptr keys roots R m) :
    (InputsMem base head ptr keys roots emp ⋆ R) m := by
  rwa [← InputsMem.frame, emp_sep]

end GenericLace.Native
