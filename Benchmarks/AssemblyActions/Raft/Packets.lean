module

public import Driver
public import NetworkWord
import all Kraken.Separation

/-! DropMessage and DuplicateMessage enumerate the message map in key order.
The output contains one (key, replacement multiplicity) pair per successor.
In particular, dropping the last copy writes zero and keeps the key. -/

@[expose] public section

namespace RaftPackets
open GenericLace.Native Std.ExtHashMap

abbrev Entry := W × W

def tag (duplicate : Bool) : W := if duplicate then 1 else 0

def candidate (duplicate : Bool) (x : Entry) : Option Entry :=
  if duplicate then
    if x.2 = 1 then some (x.1, 2) else none
  else if x.2 = 0 then none else some (x.1, x.2 - 1)

theorem candidate_key {duplicate : Bool} {x y : Entry} (h : candidate duplicate x = some y) :
    x.1 = y.1 := by
  unfold candidate at h
  split at h <;> split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    rw [← h]

def enumerate (duplicate : Bool) (xs : List Entry) : List Entry :=
  xs.filterMap (candidate duplicate)

def finish (dst : W) (ys : List Entry) := ys.foldl (fun p _ => p + 16) dst

def slots (base : W) : List Entry → Mem 64 → Prop
  | [] => emp
  | x :: xs => wordAt base x.1 ⋆ (wordAt (base+8) x.2 ⋆ slots (base+16) xs)

def buffers (src dst : W) (xs ys : List Entry) : Mem 64 → Prop :=
  slots src xs ⋆ slots dst ys

def put (m : Mem 64) (dst : W) (x : Entry) :=
  write (write m dst x.1) (dst+8) x.2

inductive Scan (duplicate : Bool) :
    W → W → List Entry → Mem 64 → W → Mem 64 → Prop
  | done {src dst m} : Scan duplicate src dst [] m dst m
  | skip {src dst x xs m stop out}
      (count : Cell (src+8) x.2 m) (off : candidate duplicate x = none)
      (next : Scan duplicate (src+16) dst xs m stop out) :
      Scan duplicate src dst (x::xs) m stop out
  | emit {src dst x xs m stop out y oldKey oldVal}
      (count : Cell (src+8) x.2 m) (on : candidate duplicate x = some y)
      (key : Cell src x.1 m) (k : Cell dst oldKey m)
      (v : Cell (dst+8) oldVal (write m dst y.1))
      (next : Scan duplicate (src+16) (dst+16) xs (put m dst y) stop out) :
      Scan duplicate src dst (x::xs) m stop out

theorem scan (duplicate : Bool) (src dst : W) (xs spare : List Entry)
    (room : xs.length ≤ spare.length) (R : Mem 64 → Prop) (m : Mem 64)
    (mem : (buffers src dst xs spare ⋆ R) m) :
    let ys := enumerate duplicate xs
    ∃ out, Scan duplicate src dst xs m (finish dst ys) out ∧
      (buffers src dst xs (ys ++ spare.drop ys.length) ⋆ R) out := by
  induction xs generalizing src dst spare R m with
  | nil => exact ⟨m, .done, mem⟩
  | cons x xs ih =>
    cases spare with
    | nil => simp at room
    | cons s spare =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at room
      let extra := wordAt src x.1 ⋆ wordAt (src+8) x.2
      have separate (d : W) (ys : List Entry) (F : Mem 64 → Prop) :
          buffers src d (x::xs) ys ⋆ F = buffers (src+16) d xs ys ⋆ (extra ⋆ F) := by
        simp only [extra, buffers, slots]
        ac_rfl
      have key : Cell src x.1 m := by
        simp only [buffers, slots, sep_assoc] at mem
        exact ⟨_, mem⟩
      have count : Cell (src+8) x.2 m := by
        simp only [buffers, slots, sep_assoc] at mem
        rw [sep_comm_l] at mem
        exact ⟨_, mem⟩
      rw [separate] at mem
      cases h : candidate duplicate x with
      | none =>
        obtain ⟨out, trace, post⟩ := ih (src+16) dst (s::spare) (by simp; omega) (extra ⋆ R) m mem
        refine ⟨out, ?_, ?_⟩
        · simpa only [enumerate, List.filterMap_cons, h] using Scan.skip count h trace
        · simp only [separate, enumerate, List.filterMap_cons, h]
          exact post
      | some y =>
        rw [buffers, sep_assoc, sep_comm_l, slots, sep_assoc] at mem
        have k : Cell dst s.1 m := ⟨_, mem⟩
        have m1 := Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ y.1.toInt
        rw [sep_comm_l, sep_assoc] at m1
        have v : Cell (dst+8) s.2 (write m dst y.1) := ⟨_, m1⟩
        have m2 := Mem.storeInt_sep _ 8 _ _ _ ⟨m1, Int.toBytes_length _ _⟩ y.2.toInt
        let F := wordAt dst y.1 ⋆ (wordAt (dst+8) y.2 ⋆ (extra ⋆ R))
        have next : (buffers (src+16) (dst+16) xs spare ⋆ F) (put m dst y) := by
          refine Eq.mp (congrFun ?_ _) m2
          simp only [F, buffers, wordAt]
          ac_rfl
        obtain ⟨out, trace, post⟩ := ih (src+16) (dst+16) spare room F _ next
        refine ⟨out, ?_, ?_⟩
        · simpa only [enumerate, List.filterMap_cons, h, finish, List.foldl_cons]
            using Scan.emit count h key k v trace
        · simp only [separate, enumerate, List.filterMap_cons, h, List.length_cons,
            List.cons_append, List.drop_succ_cons]
          refine Eq.mp (congrFun ?_ _) post
          simp only [F, buffers, slots, enumerate]
          ac_rfl

theorem pred (n : Nat) : BitVec.ofNat 64 (n + 1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem notZero (n : Nat) (small : n+1 < 2 ^ 64) : BitVec.ofNat 64 (n+1) ≠ 0 := by
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt small]

end RaftPackets
