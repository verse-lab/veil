module

public import Intern
public import Commit
import all Kraken.Separation

/-! Materialize a candidate from slices of immutable storage, including
unchanged spans of the current snapshot and freshly emitted fields.
Different slices may be empty, overlap or refer to the same words. -/

@[expose] public section

namespace RaftGather
open GenericLace.Native Std.ExtHashMap
open GenericLace.Native.Snapshots (bytes readWords dataAt)
open RaftCommit (word)

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Parts := List (List W)

def Read (m : Mem 64) (src : W) : Parts → Prop
  | [] => True
  | xs :: xss => ∃ p, Cell src p m ∧ Cell (src+8) (word xs.length) m ∧ readWords m p xs ∧
      Read m (src+16) xss

def source (d : Mem 64) : Mem 64 → Prop := fun m => m = d

def spare (d : Mem 64) (p old : W) (xs : List W) : Mem 64 → Prop :=
  wordAt p old ⋆ (source d ⋆ wordsAt (p+24) xs)

inductive Copied : W → W → List W → Mem 64 → Mem 64 → Prop
  | done {p q m} : Copied p q [] m m
  | more {p q x xs m out old}
      (read : Cell p x m) (writeable : Cell q old m)
      (tail : Copied (p+8) (q+8) xs (write m q x) out) :
      Copied p q (x :: xs) m out

inductive Built : W → W → Parts → Mem 64 → Mem 64 → Prop
  | done {src dst m} : Built src dst [] m m
  | more {src dst p xs xss m next out}
      (ptr : Cell src p m) (count : Cell (src+8) (word xs.length) m)
      (copy : Copied p dst xs m next)
      (tail : Built (src+16) (dst+bytes xs) xss next out) :
      Built src dst (xs :: xss) m out

variable {d m : Mem 64} {R : Mem 64 → Prop}

theorem cons_bytes (x : W) (xs : List W) : bytes (x :: xs) = 8 + bytes xs := by
  simp only [bytes, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ 8,
    BitVec.ofNat_add]
  rfl

theorem append_bytes (xs ys : List W) : bytes (xs ++ ys) = bytes xs + bytes ys := by
  rw [bytes, List.length_append, Nat.add_mul, BitVec.ofNat_add]; rfl

private theorem join (p : W) (xs ys : List W) :
    wordsAt p (xs ++ ys) = wordsAt p xs ⋆ wordsAt (p+bytes xs) ys := by
  induction xs generalizing p with
  | nil => simp [wordsAt, bytes, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, wordsAt, wordsAt, cons_bytes, ← BitVec.add_assoc, ih, sep_assoc]

private theorem lift (mem : (source d ⋆ R) m) (p x : W) (h : Cell p x d) : Cell p x m := by
  obtain ⟨F, cell⟩ := h
  have full : ((wordAt p x ⋆ F) ⋆ R) m :=
    sep_mono (fun _ eq => eq.symm ▸ cell) (fun _ => id) mem
  rw [sep_assoc] at full
  exact ⟨_, full⟩

private theorem copy (p q : W) (xs old : List W) (len : old.length = xs.length)
    (read : readWords d p xs) (R : Mem 64 → Prop) (m : Mem 64)
    (mem : ((source d ⋆ wordsAt q old) ⋆ R) m) :
    ∃ out, Copied p q xs m out ∧ ((source d ⋆ wordsAt q xs) ⋆ R) out := by
  induction xs generalizing p q old R m with
  | nil => cases old <;> first | exact ⟨m, .done, mem⟩ | simp at len
  | cons x xs ih =>
    cases old with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨cell, rest⟩ := read
      rw [sep_assoc] at mem
      have read := lift mem _ _ cell
      rw [sep_comm_l, wordsAt, sep_assoc] at mem
      have writable : Cell q y m := ⟨_, mem⟩
      have post := Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ x.toInt
      have next : ((source d ⋆ wordsAt (q+8) ys) ⋆ (wordAt q x ⋆ R)) (write m q x) := by
        refine Eq.mp (congrFun ?_ _) post
        simp only [wordAt]; ac_rfl
      obtain ⟨out, trace, post⟩ := ih (p+8) (q+8) ys (by simpa using len) rest _ _ next
      refine ⟨out, .more read writable trace, ?_⟩
      rw [wordsAt]
      refine Eq.mp (congrFun ?_ _) post
      ac_rfl

theorem gather (src dst : W) (xss : Parts) (old : List W) (len : old.length = xss.flatten.length)
    (read : Read d src xss) (R : Mem 64 → Prop) (m : Mem 64)
    (mem : ((source d ⋆ wordsAt dst old) ⋆ R) m) :
    ∃ out, Built src dst xss m out ∧ ((source d ⋆ wordsAt dst xss.flatten) ⋆ R) out := by
  induction xss generalizing src dst old R m with
  | nil => cases old <;> first | exact ⟨m, .done, mem⟩ | simp at len
  | cons xs xss ih =>
    obtain ⟨p, ptr, count, cells, rest⟩ := read
    rw [List.flatten_cons, List.length_append] at len
    rw [sep_assoc] at mem
    have pointer := lift mem _ _ ptr
    have length := lift mem _ _ count
    have same : (old.take xs.length).length = xs.length := by simp [len]
    have offset : bytes (old.take xs.length) = bytes xs := by rw [bytes, same]; rfl
    have split : wordsAt dst old = wordsAt dst (old.take xs.length) ⋆
        wordsAt (dst+bytes xs) (old.drop xs.length) := by
      conv => lhs; rw [← List.take_append_drop xs.length old]
      rw [join, offset]
    rw [split, sep_assoc, ← sep_assoc] at mem
    obtain ⟨next, copied, partialMem⟩ := copy p dst xs _ same cells _ _ mem
    rw [sep_assoc, sep_comm_l (wordsAt dst xs), ← sep_assoc] at partialMem
    obtain ⟨out, tail, post⟩ := ih (src+16) (dst+bytes xs) (old.drop xs.length)
      (by simp [len]) rest _ _ partialMem
    refine ⟨out, .more pointer length copied tail, ?_⟩
    rw [List.flatten_cons, join]
    refine Eq.mp (congrFun ?_ _) post
    ac_rfl

theorem build (src p prior : W) (parts : Parts) (old : List W)
    (len : old.length = parts.flatten.length) (read : Read d src parts)
    (mem : (spare d p prior old ⋆ R) m) :
    ∃ out, Built src (p+24) parts m out ∧ Cell p prior out ∧
      ((source d ⋆ dataAt p parts.flatten) ⋆ R) (write out p (bytes parts.flatten)) := by
  rw [spare, sep_assoc, sep_comm_l] at mem
  obtain ⟨out, trace, post⟩ := gather src (p+24) parts old len read _ _ mem
  rw [sep_comm_l] at post
  refine ⟨out, trace, ⟨_, post⟩, ?_⟩
  have done := Mem.storeInt_sep _ 8 _ _ _ ⟨post, Int.toBytes_length _ _⟩ (bytes parts.flatten).toInt
  refine Eq.mp (congrFun ?_ _) done
  simp only [dataAt, wordAt]; ac_rfl

end RaftGather
