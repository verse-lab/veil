module

public import Retained
public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Keep
open GenericLace.Native Std.ExtHashMap Lasso Lasso.InternNat

structure Item (σ : Type u) where
  target : σ
  marks : Std.HashSet Nat
  bits : Nat

variable {σ : Type u}

/-- The producer may omit option payloads in the no-option case. -/
def row (opts : Bool) (xs : List (Item σ)) :=
  ((xs.map Item.target).toArray, (xs.map Item.marks).toArray,
    if opts then (xs.map Item.bits).toArray else #[])

def select (p : σ → Bool) (xs : List (Item σ)) := xs.filter fun x => p x.target

private theorem combine {α : Type u} {β : Type v} {γ : Type w} (xs : List α)
    (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g) = xs.map (fun x => (f x, g x)) := by
  induction xs <;> simp_all [List.zip_cons_cons]

theorem filter (p : σ → Bool) (opts : Bool) (xs : List (Item σ)) :
    filterExpand (row opts xs) p = row opts (select p xs) := by
  cases opts <;> cases xs <;>
    simp only [filterExpand, row, select, Bool.false_eq_true, ite_false, ite_true,
      Array.isEmpty, List.size_toArray, List.length_map, List.length_nil, List.length_cons,
      Nat.succ_ne_zero, decide_eq_true_eq, Prod.mk.injEq, ← Array.toList_inj,
      Array.toList_map, Array.toList_filter, Array.toList_zip, combine, List.filter_map,
      Function.comp_def, List.map_map] <;> simp

def mask (x : Item σ) := BitVec.ofNat 64 (marksToBitmask x.marks)
def pair (opts : Bool) (x : Item σ) := (x.target, if opts then x.bits else 0)

private theorem pairs (opts : Bool) (xs : List (Item σ)) (k : Nat) :
    Scan.pairs (row opts xs).1 (row opts xs).2.2 k =
      (xs.drop k).map (pair opts) := by
  rw [Scan.pairs]
  split
  · rename_i h
    have ix : k < xs.length := by simpa [row] using h
    rw [pairs opts xs (k+1), List.drop_eq_getElem_cons ix, List.map_cons]
    cases opts <;> simp [row, pair, ix]
  · rename_i h
    have hx : xs.length ≤ k := Nat.le_of_not_gt (by simpa [row] using h)
    simp [List.drop_eq_nil_of_le hx]
termination_by xs.length - k
decreasing_by simp [row] at *; omega

def output (ptr : σ → W) (opts : Bool) (d l : W) (xs : List (Item σ)) :=
  Scan.packed ptr d (xs.map (pair opts)) ⋆ wordsAt l (xs.map mask)

theorem filtered (ptr : σ → W) (p : σ → Bool) (opts : Bool) (d l : W) (xs : List (Item σ)) :
    let e := filterExpand (row opts xs) p
    (select p xs).length = e.1.size ∧
    output ptr opts d l (select p xs) =
      Scan.packed ptr d (Scan.pairs e.1 e.2.2 0) ⋆
        wordsAt l (e.2.1.toList.map fun x => BitVec.ofNat 64 (marksToBitmask x)) := by
  rw [filter]
  dsimp only
  rw [pairs, List.drop_zero]
  simp [output, row, Function.comp_def]
  rfl

end GenericLasso.Interned.Keep
