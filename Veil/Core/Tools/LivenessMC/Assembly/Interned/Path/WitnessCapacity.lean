module

public import WitnessStitch
import all Lasso.SCC.WitnessExtraction

/-! A bound on the size of the witness output array, independent of
the number of graph edges or the number of paths explored by BFS. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso

variable {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ]
  (keys : List σ) (nd : keys.Nodup) (domain : Std.HashSet σ)
  (succs : σ → Array σ) (closed : ∀ q ∈ keys, (succs q).toList ⊆ keys)
  (stamp : W)

def Range (keys : List σ) (d : Nat) (xs : Frontier σ) :=
  ∀ p ∈ xs, p.1 ∈ keys ∧ p.2.length ≤ d

include nd closed in
private theorem level_bound (seen : σ → W) (front : Frontier σ) (d : Nat)
    (bound : Range keys d front) :
    let r := level domain succs stamp seen front
    Range keys (d+1) r.2 ∧ r.2.length + available keys stamp r.1 ≤ available keys stamp seen := by
  induction front generalizing seen with
  | nil => exact ⟨by simp [Range,level],by simp [level]⟩
  | cons p front ih =>
    obtain ⟨v,path⟩ := p
    have inside : v ∈ keys := (bound _ List.mem_cons_self).1
    have short : path.length ≤ d := (bound _ List.mem_cons_self).2
    let r := enqueue domain 1 stamp seen (succs v).toList
    have lim : r.2.length + available keys stamp r.1 ≤ available keys stamp seen :=
      capacity domain (by decide : (1 : W) ≠ 0) stamp seen _ (closed v inside) nd
    obtain ⟨ok,cap⟩ := ih r.1 (fun _ h => bound _ (List.mem_cons_of_mem _ h))
    rw [level]
    refine ⟨?_,?_⟩
    · intro p mem
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp left
        exact ⟨closed _ inside (subset _ _ _ _ _ hq),Nat.succ_le_succ short⟩
      exact ok _ right
    · simp only [List.length_append,List.length_map]
      unfold r at lim cap; omega

include nd closed in
private theorem path_bound (target : σ → Bool) {seen : σ → W} {front : Frontier σ} {path : List σ}
    (search : Search domain succs target stamp seen front (some path)) (d : Nat)
    (bound : Range keys d front) : path.length ≤ d + available keys stamp seen := by
  generalize eq : some path = answer at search
  induction search generalizing d with
  | @found seen front q qs hit =>
    rw [Option.some.injEq] at eq
    subst path
    have lim : qs.length ≤ d := (bound _ (List.mem_of_find?_eq_some hit)).2
    rw [List.length_reverse];omega
  | empty => contradiction
  | @next seen front answer miss more run ih =>
    obtain ⟨ok,cap⟩ := level_bound keys nd domain succs closed stamp seen front d bound
    have := ih (d+1) ok eq
    have := List.length_pos_iff.mpr more
    omega

variable [LawfulHashable σ]

include nd closed in
theorem bfs_bound (v : σ) (inside : v ∈ keys) (target : σ → Bool) {path : List σ}
    (found : bfsFindPath domain succs [v] target = some path) : path.length ≤ keys.length+1 := by
  have work := bfs_correct domain succs [v] target 1 (fun _ => 0) (by intro;decide)
  rw [found] at work
  let r := enqueue domain 0 1 (fun _ => 0) [v]
  have first : Range keys 1 (r.2.map fun q => (q,[q])) := by
    intro p mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    have eq : q = v := List.mem_singleton.mp (subset _ _ _ _ _ hq)
    exact ⟨eq.symm ▸ inside,Nat.le_refl _⟩
  have lim : path.length ≤ 1 + available keys 1 r.1 :=
    path_bound keys nd domain succs closed 1 target work 1 first
  have : available keys 1 r.1 ≤ keys.length := List.length_filter_le _ _
  omega

include nd closed in
theorem connector_bound (v w : σ) (inside : v ∈ keys) :
    (connector domain succs v w).length ≤ keys.length+1 := by
  unfold connector
  cases eq : bfsFindPath domain succs [v] (· == w) with
  | none => simp
  | some path => exact bfs_bound keys nd domain succs closed v inside _ eq

def cost : Request σ → Nat
  | .first | .link .. => 2
  | .seek _ need => need.size + 1
  | .close _ => 1

def source (g : Graph σ) : Request σ → σ
  | .first | .link .. => g.anchor
  | .seek v _ | .close v => v

def legal (keys : List σ) (g : Graph σ) : Request σ → Prop
  | .first => g.anchor ∈ keys
  | .link _ b => g.anchor ∈ keys ∧ b ∈ keys
  | .seek v _ | .close v => v ∈ keys

omit [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ] in
theorem next_bound (v : σ) (need : MarkSet) :
    cost (Graph.next v need) ≤ need.size+1 := by
  rw [Graph.next];split <;> simp [cost]

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem next_legal {g : Graph σ} (v : σ) (need : MarkSet) (h : v ∈ keys) :
    legal keys (σ := σ) (g := g) (Graph.next v need) := by
  rw [Graph.next]; split <;> exact h

include nd in
theorem Graph.Route.bound {g : Graph σ} {req : Request σ} {path : List σ}
    (route : g.Route req path) (valid : legal keys g req)
    (members : ∀ v ∈ g.scc, v ∈ keys)
    (ok : ∀ v ∈ keys, (g.succs v).toList ⊆ keys) :
    path.length ≤ cost req * (keys.length+1) := by
  induction route with
  | absent no => simp
  | first e rest ih =>
    have inside := (findAnyEdge_sound _ _ _ _ e).2.1
    exact ih ⟨valid,members _ (Std.HashSet.mem_iff_contains.mpr inside)⟩
  | @link a b path rest ih =>
    have lim := connector_bound keys nd g.scc g.succs ok g.anchor a valid.1
    have := ih valid.2
    rw [List.length_append];simp only [cost] at this ⊢;omega
  | @close v => simpa [cost] using connector_bound keys nd g.scc g.succs ok v g.anchor valid
  | fail => simp
  | @edge cur need path a b rest fit hit last choice tail ih =>
    obtain ⟨_,inside,proof⟩ := pickMarkedNext_sound _ _ _ _ _ _ choice
    have lim := bfs_bound keys nd g.scc g.succs ok cur valid _ hit
    have dec : (remove need (g.labels a b)).size < need.size :=
      size_filter_not_contains_lt _ _ proof
    have bound := Nat.le_trans (next_bound b (remove need (g.labels a b))) dec
    have tailBound := ih (next_legal keys b _ (members b (Std.HashSet.mem_iff_contains.mpr inside)))
    have := Nat.le_trans tailBound (Nat.mul_le_mul_right (keys.length+1) bound)
    rw [List.length_append,cost,Nat.succ_mul]
    omega

end GenericLasso.Interned.Path.Stitch
