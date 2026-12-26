module

public import Lasso.SCC.WitnessExtraction
import all Lasso.SCC.WitnessExtraction

/-! The exact least-depth stem, including BFS tie breaking, depends
only on the part of the domain reachable from the starts. The original
dead-set bitmap need not remain in memory during the restricted passes. -/
@[expose] public section

namespace GenericLasso.Interned.Prune
open Lasso

variable {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]
  {domain larger : Std.HashSet σ} {succs : σ → Array σ} {starts : List σ}
  (safe : σ → Prop) (left : ∀ q, safe q → q ∈ larger)
  (right : ∀ q, safe q → q ∈ domain) (closed : ∀ q, safe q → ∀ v ∈ succs q, safe v)

omit [LawfulBEq σ] [LawfulHashable σ] in
include left right in
private theorem collect_same (seen : Std.HashSet σ) (xs : List (σ × List σ))
    (ok : ∀ x ∈ xs, safe x.1) :
    collectNew larger seen xs = collectNew domain seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q,path⟩ := x
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp ok
    rw [collectNew,collectNew]
    simp only [Std.HashSet.mem_iff_contains.mp (left q here),
      Std.HashSet.mem_iff_contains.mp (right q here),ite_true,ih _ rest]

omit [LawfulBEq σ] [LawfulHashable σ] in
include left right closed in
private theorem expand_same (seen : Std.HashSet σ) (xs : List (σ × List σ))
    (ok : ∀ x ∈ xs, safe x.1) :
    bfsExpandLevel larger succs seen xs = bfsExpandLevel domain succs seen xs ∧
    ∀ x ∈ (bfsExpandLevel domain succs seen xs).2, safe x.1 := by
  let choices := xs.flatMap fun (q,path) => (succs q).toList.map fun d => (d,d::path)
  have legal : ∀ x ∈ choices, safe x.1 := by
    intro x hx
    obtain ⟨⟨q,path⟩,hq,edge⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp edge
    exact closed q (ok _ hq) d (Array.mem_def.mpr hd)
  exact ⟨collect_same safe left right seen choices legal,
    fun x hx => legal x (collectNew_kept_subset_candidates domain seen choices x hx)⟩

include left right closed in
private theorem bfs_same (goal : σ → Bool) (seen : Std.HashSet σ)
    (l : ∀ q, seen.contains q → larger.contains q)
    (r : ∀ q, seen.contains q → domain.contains q)
    (xs : List (σ × List σ)) (ok : ∀ x ∈ xs, safe x.1) :
    bfsGo larger succs goal seen l xs = bfsGo domain succs goal seen r xs := by
  cases found : xs.find? (fun p => goal p.1) with
  | some hit =>
    obtain ⟨q,path⟩ := hit
    rw [bfsGo_found_eq _ _ _ _ _ _ _ _ found,bfsGo_found_eq _ _ _ _ _ _ _ _ found]
  | none =>
    obtain ⟨same,legal⟩ := expand_same safe left right closed seen xs ok
    rcases eq : bfsExpandLevel domain succs seen xs with ⟨next,ys⟩
    rw [eq] at same legal
    cases ys with
    | nil =>
      rw [bfsGo_expand_empty_eq _ _ _ _ _ _ found _ same,
        bfsGo_expand_empty_eq _ _ _ _ _ _ found _ eq]
    | cons hd tl =>
      have l' := bfsExpandLevel_subset_domain larger succs seen xs l
      have r' := bfsExpandLevel_subset_domain domain succs seen xs r
      rw [same] at l'
      rw [eq] at r'
      have grow := bfsExpandLevel_size_eq domain succs seen xs
      rw [eq,List.length_cons] at grow
      have strict : seen.size < next.size := by dsimp only at grow; omega
      have fit := size_le_of_confined domain next r'
      rw [bfsGo_expand_cons_eq _ _ _ _ _ _ found _ _ _ same l',
        bfsGo_expand_cons_eq _ _ _ _ _ _ found _ _ _ eq r']
      exact bfs_same goal next l' r' (hd::tl) legal
termination_by domain.size - seen.size
decreasing_by omega

private theorem begin_eq (domain : Std.HashSet σ)
    (initial : ∀ q ∈ starts, q ∈ domain) (goal : σ → Bool) :
    bfsFindPath domain succs starts goal =
      bfsGo domain succs goal (Std.HashSet.ofList starts) (by
        intro q hq
        have h := List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp (Std.HashSet.mem_iff_contains.mpr hq))
        exact Std.HashSet.mem_iff_contains.mp (initial q h))
        (starts.map fun q => (q,[q])) := by
  have eq : starts.filter domain.contains = starts :=
    List.filter_eq_self.mpr fun q hq => Std.HashSet.mem_iff_contains.mp (initial q hq)
  unfold bfsFindPath
  simp only [eq]

include left right closed in
theorem bfs_common (initial : ∀ q ∈ starts, safe q) (goal : σ → Bool) :
    bfsFindPath larger succs starts goal = bfsFindPath domain succs starts goal := by
  rw [begin_eq larger (fun q hq => left _ (initial q hq)),
    begin_eq domain (fun q hq => right _ (initial q hq))]
  apply bfs_same safe left right closed
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact initial q hq

theorem bfs_domain (initial : ∀ q ∈ starts, q ∈ domain)
    (done : ∀ q ∈ domain, ∀ v ∈ succs q, v ∈ domain)
    (sub : ∀ q ∈ domain, q ∈ larger) (goal : σ → Bool) :
    bfsFindPath larger succs starts goal = bfsFindPath domain succs starts goal :=
  bfs_common (· ∈ domain) sub (fun _ h => h) done initial goal

/-- Equality includes the actual sequence of vertices. Neither search
can observe a domain membership test on an unreachable state. -/
theorem bfs_reachable (ambient : ∀ q, Reachable starts succs q → q ∈ larger)
    (dead : ∀ q, Reachable starts succs q → q ∈ domain) (goal : σ → Bool) :
    bfsFindPath larger succs starts goal = bfsFindPath domain succs starts goal :=
  bfs_common (Reachable starts succs) ambient dead (fun _ h _ edge => .step h edge)
    (fun _ h => .base h) goal

end GenericLasso.Interned.Prune
