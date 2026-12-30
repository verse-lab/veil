module

public import WitnessWindow
import all Kraken.Separation

/-! A sequence of BFS paths shares a single forward output buffer. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Stack Std.ExtHashMap

variable {σ : Type u}

def emitted (fallback : σ) (path : List σ) : List σ :=
  if path.isEmpty then [fallback] else path.reverse

def saved (ptr : σ → W) (p : W) (xs : List σ) (slots : List W) :=
  wordsAt p (xs.map ptr ++ slots)

theorem saved_split (ptr : σ → W) (base : W) (xs : List σ) (slots : List W) (n : Nat) :
    saved ptr base xs slots =
      wordsAt base (xs.map ptr) ⋆
       (wordsAt (endAt base xs.length 8) (slots.take n) ⋆
        wordsAt (endAt base (xs.length+min n slots.length) 8) (slots.drop n)) := by
  have h := words_append (endAt base xs.length 8) (slots.take n) (slots.drop n)
  rw [List.take_append_drop,List.length_take,←end_add] at h
  rw [saved,words_append,List.length_map,h]

theorem saved_append (ptr : σ → W) (base : W) (xs ys : List σ) (slots : List W) :
    saved ptr base (xs ++ ys) (slots.drop ys.length) =
      wordsAt base (xs.map ptr) ⋆
       (wordsAt (endAt base xs.length 8) (ys.map ptr) ⋆
        wordsAt (endAt base (xs.length+ys.length) 8) (slots.drop ys.length)) := by
  rw [saved,List.map_append,List.append_assoc,words_append,words_append,
    List.length_map,List.length_map,end_add]

theorem write_default {pool R : Region} {d old : W} {m : Mem 64} (fallback : W)
    (mem : (pool ⋆ (wordsAt d [old] ⋆ R)) m) :
    Cell d old m ∧ (pool ⋆ (wordsAt d [fallback] ⋆ R)) (write m d fallback) := by
  simp only [wordsAt,sep_emp] at mem ⊢
  rw [sep_comm_l] at mem
  refine ⟨⟨_,mem⟩,?_⟩
  rw [sep_comm_l]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ _

end GenericLasso.Interned.Path
