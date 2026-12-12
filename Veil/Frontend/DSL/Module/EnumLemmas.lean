module

public import Smt.Reconstruct.Prop.Core
import Init.Data.List.Nat.Pairwise

/-!
# Distinctness and quantifier expansion for Veil enums

The class generated for `enum T = {A, B}` supplies both `distinct` and `complete`.

* `distinct` says that `[A, B]` has no duplicates. The enum elaborator registers each value as a
  trigger for this fact. `@[grind →] tags_of_distinct` gives `grind` a function that numbers the
  values in declaration order. `@[grind norm] tag_step` exposes `tag A = 0` and `tag B = 1`,
  so even an equality derived indirectly between `A` and `B` yields `0 = 1`. These two rules
  are global and also apply to ordinary lists matching their patterns.
* `complete` says that every `x : T` equals one of the listed values. The private membership
  lemmas let `forall_of_complete` and `exists_of_complete` turn quantifiers into `P A ∧ P B`
  and `P A ∨ P B`, respectively. The elaborator applies these theorems directly to prove
  `T_EnumClass.forall_T` and `T_EnumClass.exists_T`. Use the generated lemmas explicitly with
  `simp only` when a proof needs to enumerate the values.
-/

public section
namespace Veil.Enum

/-- Expose one value's index to congruence closure and continue with the tail. -/
@[grind norm] theorem tag_step (f : α → Nat) (a : α) (xs : List α) (i : Nat) :
    ((a :: xs).map f = List.range' i (a :: xs).length) ↔
      f a = i ∧ xs.map f = List.range' (i + 1) xs.length := by
  simp [List.range']

/-- Number the elements of a duplicate-free list in declaration order. -/
@[grind →] theorem tags_of_distinct {α : Type} {xs : List α} (hd : distinctN xs) :
    ∃ tag : α → Nat, xs.map tag = List.range' 0 xs.length := by
  classical
  have hn := (distinctN_pairwise_neq _).mp hd
  refine ⟨fun x => xs.idxOf x, List.ext_getElem (by simp) ?_⟩
  intro i hi hj
  simp [hn]

private theorem forall_mem_iff (vs : List α) (P : α → Prop) :
    (∀ x ∈ vs, P x) ↔ andN (vs.map P) := by
  induction vs with
  | nil => simp [andN]
  | cons v vs ih => simp [andN_cons_append, ← ih]

private theorem exists_mem_iff (vs : List α) (P : α → Prop) :
    (∃ x ∈ vs, P x) ↔ orN (vs.map P) := by
  induction vs with
  | nil => simp [orN]
  | cons v vs ih => simp [orN_cons_append, ← ih]

private theorem mem_of_complete (vs : List α) (complete : ∀ x, orN (vs.map (x = ·))) (x : α) :
    x ∈ vs :=
  let ⟨_, hv, he⟩ := (exists_mem_iff vs (x = ·)).mpr (complete x)
  he ▸ hv

/-- On a literal list, `andN (vs.map P)` reduces to the conjunction in the generated theorem. -/
theorem forall_of_complete (vs : List α) (complete : ∀ x, orN (vs.map (x = ·))) (P : α → Prop) :
    (∀ x, P x) ↔ andN (vs.map P) :=
  (Iff.intro (fun h x _ => h x) (fun h x => h x (mem_of_complete vs complete x))).trans
    (forall_mem_iff vs P)

/-- On a literal list, `orN (vs.map P)` reduces to the disjunction in the generated theorem. -/
theorem exists_of_complete (vs : List α) (complete : ∀ x, orN (vs.map (x = ·))) (P : α → Prop) :
    (∃ x, P x) ↔ orN (vs.map P) :=
  (Iff.intro (fun ⟨x, hx⟩ => ⟨x, mem_of_complete vs complete x, hx⟩)
    (fun ⟨x, _, hx⟩ => ⟨x, hx⟩)).trans (exists_mem_iff vs P)

end Veil.Enum
