module

/-
`nodup_flatMap` is adapted from `Mathlib.Data.List.Nodup`.
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Mario Carneiro, Kenny Lau
-/

public import Batteries.Data.List.Lemmas
meta import Aesop

@[expose] public section

namespace Veil.List

open _root_.List

theorem nodup_flatMap {l : List α} {f : α → List β} :
    (l.flatMap f).Nodup ↔ (∀ x ∈ l, (f x).Nodup) ∧
      l.Pairwise (fun a b => ∀ x ∈ f a, x ∉ f b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [flatMap_cons, nodup_append, ih, forall_mem_cons, pairwise_cons]
    simp only [mem_flatMap]
    aesop

/-- Like `foldlIdx`, but passes the final index (`start + l.length`) and accumulator to `final`. -/
@[specialize] def foldlIdxWithLengthReturned (f : Nat → α → β → α) (final : Nat → α → γ) (init : α) :
    List β → (start : Nat := 0) → γ
  | [], s => final s init
  | b :: l, s => foldlIdxWithLengthReturned f final (f s init b) l (s + 1)

/-- Returning the final index agrees with an ordinary indexed fold and the list length. -/
theorem foldlIdxWithLengthReturned_eq_foldlIdx
    (f : Nat → α → β → α) (final : Nat → α → γ) (init : α) (l : List β) (start : Nat) :
    foldlIdxWithLengthReturned f final init l start =
      final (start + l.length) (l.foldlIdx f init start) := by
  induction l generalizing init start with
  | nil => rfl
  | cons b l ih => simp only [foldlIdxWithLengthReturned] ; grind

end Veil.List
