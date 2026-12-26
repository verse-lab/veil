module

public import Lasso

/-!
Reduce transition-based generalized Büchi acceptance to reachability.
The monitor guesses the first cycle edge and records all marks from that
edge onwards. Saving on an edge ensures even a cycle with no required
marks has positive length.
-/

@[expose] public section

namespace GenericLasso.Fast

inductive Phase (α : Type) where
  | «prefix» (x : α)
  | track (saved current : α) (seen : Nat → Prop)

inductive Move {α : Type} (succ : α → Array α) (marks : α → α → Std.HashSet Nat) :
    Phase α → Phase α → Prop where
  | skip {x y} (e : y ∈ succ x) : Move succ marks (.prefix x) (.prefix y)
  | save {x y} (e : y ∈ succ x) :
    Move succ marks (.prefix x) (.track x y (fun m => m ∈ marks x y))
  | advance {z x y seen} (e : y ∈ succ x) :
    Move succ marks (.track z x seen) (.track z y (fun m => seen m ∨ m ∈ marks x y))

def Accept {α : Type} (n : Nat) : Phase α → Prop
  | .prefix _ => False
  | .track z x seen => z = x ∧ ∀ m, m < n → seen m

inductive Visits {α : Type} (init : List α) (succ : α → Array α)
    (marks : α → α → Std.HashSet Nat) : Phase α → Prop where
  | root {x} (mem : x ∈ init) : Visits init succ marks (.prefix x)
  | step {p q} (prev : Visits init succ marks p) (e : Move succ marks p q) :
    Visits init succ marks q

/-- During tracking, `path` contains the sources of the traversed edges.
The current state lies just beyond its end. -/
private def History {α : Type} (init : List α) (succ : α → Array α)
    (marks : α → α → Std.HashSet Nat) : Phase α → Prop
  | .prefix x => Lasso.Reachable init succ x
  | .track z x seen =>
    Lasso.Reachable init succ z ∧
    ∃ (path : List α) (hne : path ≠ []), path.head hne = z ∧
      (∀ i, (hi : i + 1 < path.length) → path[i + 1] ∈ succ path[i]) ∧
      x ∈ succ (path.getLast hne) ∧
      ∀ m, seen m → ∃ (i : Nat) (hi : i < path.length),
        m ∈ marks path[i] ((path ++ [x])[i + 1]'(by simp; omega))

variable {α : Type} {init : List α} {succ : α → Array α}
  {marks : α → α → Std.HashSet Nat} {n : Nat}

private theorem history_of_visits {p : Phase α} (h : Visits init succ marks p) :
    History init succ marks p := by
  induction h with
  | root mem => exact Lasso.Reachable.base mem
  | step _ e ih =>
    cases e with
    | skip e => exact Lasso.Reachable.step ih e
    | @save x y e =>
      refine ⟨ih, [x], by simp, rfl, by simp, by simpa using e, ?_⟩
      intro m hm
      exact ⟨0, by simp, hm⟩
    | @advance z x y seen e =>
      obtain ⟨hr, path, hne, hhead, chain, last, cover⟩ := ih
      refine ⟨hr, path ++ [x], by simp,
        (Lasso.head_append_singleton_eq path x hne).trans hhead,
        Lasso.chain_append_singleton path x chain hne last, by simpa using e, ?_⟩
      intro m hm
      rcases hm with hm | hm
      · obtain ⟨i, hi, he⟩ := cover m hm
        have hnext : i + 1 < (path ++ [x]).length := by simp; omega
        refine ⟨i, by omega, ?_⟩
        rw [List.getElem_append_left hi, List.getElem_append_left hnext]
        exact he
      · refine ⟨path.length, by simp, ?_⟩
        simpa using hm

private theorem cycle_of_accept {p : Phase α} (h : Visits init succ marks p)
    (ha : Accept n p) : Nonempty (Lasso.TAcceptingCycle init succ marks n) := by
  cases p with
  | «prefix» _ => exact False.elim ha
  | track z x seen =>
    obtain ⟨rfl, allMarks⟩ := ha
    obtain ⟨hr, path, hne, hhead, chain, last, cover⟩ := history_of_visits h
    obtain ⟨stem, hs, hinit, hend, hchain⟩ := hr.toChain
    refine ⟨{
      stem := stem
      cycle := path
      stem_nonempty := List.length_pos_iff.mpr hs
      cycle_nonempty := List.length_pos_iff.mpr hne
      stem_head_initial := hinit
      stem_chain := hchain
      overlap := hend.trans hhead.symm
      cycle_chain := chain
      cycle_back := hhead.symm ▸ last
      cycle_covers_marks := ?_ }⟩
    intro m hm
    obtain ⟨i, hi, he⟩ := cover m (allMarks m hm)
    refine ⟨i, hi, ?_⟩
    by_cases hlt : i + 1 < path.length
    · simpa only [Nat.mod_eq_of_lt hlt, List.getElem_append_left hlt] using he
    · have heq : i + 1 = path.length := by omega
      simpa [heq, ← hhead, List.head_eq_getElem] using he

private theorem visits_of_cycle (ac : Lasso.TAcceptingCycle init succ marks n) :
    ∃ p, Visits init succ marks p ∧ Accept n p := by
  have pos := ac.cycle_nonempty
  have hne := List.ne_nil_of_length_pos pos
  let atIdx (i : Nat) := ac.cycle[i % ac.cycle.length]'(Nat.mod_lt _ pos)
  have start : Visits init succ marks (.prefix (atIdx 0)) := by
    have stem := Lasso.chain_closure (P := fun x => Visits init succ marks (.prefix x))
      ac.stem (List.ne_nil_of_length_pos ac.stem_nonempty) (.root ac.stem_head_initial)
      ac.stem_chain (fun _ _ h e => .step h (.skip e))
    have head : atIdx 0 = ac.cycle.head hne := by simp [atIdx, List.head_eq_getElem]
    rw [head, ← ac.overlap, List.getLast_eq_getElem]
    apply stem
  have step (i : Nat) (hi : i < ac.cycle.length) : atIdx (i + 1) ∈ succ (atIdx i) := by
    simpa only [atIdx, Nat.mod_eq_of_lt hi] using ac.cycle_succ_mem hne i hi
  -- After edge i, every mark on edges 0 through i has been recorded.
  have track (i : Nat) (hi : i < ac.cycle.length) :
      ∃ seen, Visits init succ marks (.track (atIdx 0) (atIdx (i + 1)) seen) ∧
        ∀ j, j ≤ i → ∀ m, m ∈ marks (atIdx j) (atIdx (j + 1)) → seen m := by
    induction i with
    | zero =>
      refine ⟨_, .step start (.save (step 0 hi)), ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst j
      exact fun _ h => h
    | succ i ih =>
      obtain ⟨seen, prev, marksSeen⟩ := ih (by omega)
      refine ⟨_, .step prev (.advance (step _ hi)), ?_⟩
      intro j hj m hm
      rcases Nat.le_or_eq_of_le_succ hj with le | rfl
      · exact Or.inl (marksSeen j le m hm)
      · exact Or.inr hm
  obtain ⟨seen, visited, cover⟩ := track (ac.cycle.length - 1) (by omega)
  refine ⟨_, visited, ?_, ?_⟩
  · simp [atIdx, Nat.sub_add_cancel pos]
  · intro m hm
    obtain ⟨j, hj, hjm⟩ := ac.cycle_covers_marks m hm
    apply cover j (by omega) m
    simpa only [atIdx, Nat.mod_eq_of_lt hj] using hjm

/-- The monitor reaches an accepting state exactly when the graph has
a reachable nonempty cycle carrying all required transition marks. -/
theorem visits_iff {α : Type} (init : List α) (succ : α → Array α)
    (marks : α → α → Std.HashSet Nat) (n : Nat) :
    (∃ p, Visits init succ marks p ∧ Accept n p) ↔
      Nonempty (Lasso.TAcceptingCycle init succ marks n) := by
  constructor
  · rintro ⟨p, h, ha⟩
    exact cycle_of_accept h ha
  · rintro ⟨ac⟩
    exact visits_of_cycle ac

end GenericLasso.Fast
