module

public import Scan
public import Lasso.SCC.StreettPrune
import all Lasso.SCC.WitnessExtraction
import all Kraken.Separation

/-! Reconstruction uses the property marks followed by the marks of
the selected fairness options. Two machine words cover the 128 possible
indices. Search the SCC-filtered row in encounter order. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Lasso Std.ExtHashMap

abbrev MarkSet := Std.HashSet Nat
def lo (ms : MarkSet) : W := .ofNat 64 (marksToBitmask ms)
def hi (ms : MarkSet) : W := .ofNat 64 (marksToBitmask ms >>> 64)
def overlap (x y : MarkSet) := (lo x &&& lo y) ||| (hi x &&& hi y)

theorem overlap_iff (x y : MarkSet) (fit : ∀ i ∈ y, i < 128) :
    overlap x y ≠ 0 ↔ x.toList.any y.contains = true := by
  have bit (i : Nat) (lt : i < 64) :
      (overlap x y).getLsbD i = true ↔ (i ∈ x ∧ i ∈ y) ∨ (64+i ∈ x ∧ 64+i ∈ y) := by
    simp only [overlap,lo,hi,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ofNat,
      decide_eq_true lt,Bool.true_and,Nat.testBit_shiftRight,Bool.or_eq_true,Bool.and_eq_true,
      testBit_marksToBitmask]
  simp only [List.any_eq_true,Std.HashSet.mem_toList,←Std.HashSet.mem_iff_contains]
  constructor
  · intro nonzero
    by_contra absent
    apply nonzero
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [show (0 : W).getLsbD i = false from BitVec.getLsbD_zero,Bool.eq_false_iff]
    intro set
    rcases (bit i lt).mp set with h | h
    · exact absent ⟨_,h⟩
    · exact absent ⟨_,h⟩
  · rintro ⟨i,hx,hy⟩ zero
    have := fit i hy
    by_cases small : i < 64
    · have h := (bit i small).mpr (Or.inl ⟨hx,hy⟩)
      simp [zero] at h
    · have eq : 64+(i-64) = i := by omega
      have h := (bit (i-64) (by omega)).mpr (Or.inr (by rw [eq]; exact ⟨hx,hy⟩))
      simp [zero] at h

variable {σ : Type u}

def row (ptr : σ → W) (mark : σ → MarkSet) : W → List σ → Mem 64 → Prop
  | _, [] => emp
  | p, x::xs => wordAt p (ptr x) ⋆
      (wordAt (p+8) (lo (mark x)) ⋆ (wordAt (p+16) (hi (mark x)) ⋆ row ptr mark (p+24) xs))

def suffix (mark : σ → MarkSet) (remaining : MarkSet) : List σ → Nat
  | [] => 0
  | x::xs => if overlap (mark x) remaining = 0 then suffix mark remaining xs else xs.length+1

theorem bound (mark : σ → MarkSet) (remaining : MarkSet) (xs : List σ) :
    suffix mark remaining xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [suffix,List.length_cons];split <;> omega

variable [BEq σ] [Hashable σ]

theorem selected (scc : Std.HashSet σ) (mark : σ → MarkSet) (remaining : MarkSet)
    (fit : ∀ i ∈ remaining, i < 128) (xs : List σ) (inside : ∀ q ∈ xs, scc.contains q) :
    xs[xs.length - suffix mark remaining xs]? =
      xs.find? (fun q => scc.contains q && (mark q).toList.any remaining.contains) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [suffix,List.length_cons,List.find?_cons,inside x List.mem_cons_self,Bool.true_and]
    by_cases eq : overlap (mark x) remaining = 0
    · have no : (mark x).toList.any remaining.contains = false :=
        Bool.eq_false_iff.mpr (fun k => (overlap_iff _ _ fit).mpr k eq)
      have := bound mark remaining xs
      rw [ite_eq_left eq,no,show xs.length+1 - suffix mark remaining xs =
        xs.length - suffix mark remaining xs + 1 by omega,List.getElem?_cons_succ]
      exact ih (fun q h => inside q (List.mem_cons_of_mem _ h))
    · rw [ite_eq_right eq,(overlap_iff _ _ fit).mp eq,Nat.sub_self]
      rfl

theorem pick (succs : σ → Array σ) (mark : σ → σ → MarkSet)
    (scc : Std.HashSet σ) (remaining : MarkSet) (a : σ)
    (fit : ∀ i ∈ remaining, i < 128) (inside : ∀ q ∈ succs a, scc.contains q) :
    let xs := (succs a).toList
    xs[xs.length - suffix (mark a) remaining xs]? = pickMarkedNext succs mark scc remaining a :=
  selected scc _ _ fit _ (fun q h => inside q (by simpa using h))

end GenericLasso.Interned.Path
