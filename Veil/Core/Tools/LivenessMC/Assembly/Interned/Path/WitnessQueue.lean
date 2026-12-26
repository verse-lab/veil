module

public import WitnessPick
public import Stack
import all Lasso.SCC.WitnessExtraction

/-! The queue keeps equal initial vertices in order. Other rows perform
ordered first discovery. Show that this is exactly the BFS used both
by cycle reconstruction and by the stem search after a recheck. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Lasso

variable {σ : Type u} [BEq σ] [Hashable σ]

def mark (stamp : W) (x : σ) (seen : σ → W) (q : σ) := if x == q then stamp else seen q

def enqueue (domain : Std.HashSet σ) (parent stamp : W) :
    (σ → W) → List σ → (σ → W) × List σ
  | seen, [] => (seen,[])
  | seen, x::xs =>
    if domain.contains x ∧ (parent = 0 ∨ seen x ≠ stamp) then
      let (updated,kept) := enqueue domain parent stamp (mark stamp x seen) xs
      (updated,x::kept)
    else enqueue domain parent stamp seen xs

def represents (seen : σ → W) (stamp : W) (visited : Std.HashSet σ) :=
  ∀ q, seen q = stamp ↔ visited.contains q

variable [LawfulBEq σ] [LawfulHashable σ]

omit [LawfulHashable σ] in
theorem seeds (domain : Std.HashSet σ) (stamp : W) (seen : σ → W) (xs : List σ) :
    let r := enqueue domain 0 stamp seen xs
    r.2 = xs.filter domain.contains ∧
    ∀ q, r.1 q = stamp ↔ q ∈ xs.filter domain.contains ∨ seen q = stamp := by
  induction xs generalizing seen with
  | nil => simp [enqueue]
  | cons x xs ih =>
    rw [enqueue,List.filter_cons]
    by_cases inside : domain.contains x
    · simp only [inside,true_or,and_self,ite_true]
      refine ⟨congrArg (List.cons x) (ih _).1,?_⟩
      intro q
      rw [(ih _).2 q,List.mem_cons]
      by_cases eq : x = q
      · simp [eq,mark]
      · simp [mark,eq,Ne.symm eq]
    · rw [ite_eq_right (fun k => inside k.1), ite_eq_right inside]
      exact ih seen

theorem seeds_correct (domain : Std.HashSet σ) (stamp : W) (seen : σ → W) (xs : List σ)
    (fresh : ∀ q, seen q ≠ stamp) :
    let r := enqueue domain 0 stamp seen xs
    r.2 = xs.filter domain.contains ∧ represents r.1 stamp (Std.HashSet.ofList (xs.filter domain.contains)) := by
  obtain ⟨order,same⟩ := seeds domain stamp seen xs
  refine ⟨order,fun q => ?_⟩
  rw [same,or_iff_left (fresh q),←Std.HashSet.mem_iff_contains,Std.HashSet.mem_ofList,List.contains_iff_mem]

private theorem collect_correct (domain : Std.HashSet σ) {parent : W} (nonzero : parent ≠ 0)
    (stamp : W) (seen : σ → W) (visited : Std.HashSet σ) (path xs : List σ)
    (ok : represents seen stamp visited) :
    let r := enqueue domain parent stamp seen xs
    let bfs := collectNew domain visited (xs.map (fun q => (q,q::path)))
    represents r.1 stamp bfs.1 ∧ r.2.map (fun q => (q,q::path)) = bfs.2 := by
  induction xs generalizing seen visited with
  | nil => exact ⟨ok,rfl⟩
  | cons x xs ih =>
    rw [enqueue,List.map_cons]
    by_cases known : visited.contains x
    · have eq := (ok _).mpr known
      rw [collectNew_visited_eq _ _ _ _ _ known]
      simp only [eq,nonzero,ne_eq,not_true_eq_false,or_self,and_false,ite_false]
      exact ih seen visited ok
    by_cases inside : domain.contains x
    · have unseen : seen x ≠ stamp := fun h => known ((ok _).mp h)
      have next : represents (mark stamp x seen) stamp (visited.insert x) := by
        intro q
        rw [Std.HashSet.contains_insert,Bool.or_eq_true]
        by_cases eq : x = q
        · simp [eq,mark]
        · simp [mark,eq,ok q]
      rw [collectNew_new_eq _ _ _ _ _ known inside]
      rw [ite_eq_left (And.intro inside (Or.inr unseen))]
      obtain ⟨fresh,order⟩ := ih _ _ next
      exact ⟨fresh,congrArg (List.cons (x,x::path)) order⟩
    rw [collectNew_outside_eq _ _ _ _ _ known inside]
    rw [ite_eq_right (fun k => inside k.1)]
    exact ih seen visited ok

abbrev Frontier (σ : Type u) := List (σ × List σ)

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem nonroot (domain : Std.HashSet σ) {parent : W} (nz : parent ≠ 0)
    (stamp : W) (seen : σ → W) (xs : List σ) :
    enqueue domain parent stamp seen xs = enqueue domain 1 stamp seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [enqueue,nz,show (1 : W) ≠ 0 by decide,false_or,ih]

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem append_collect (domain : Std.HashSet σ) (visited : Std.HashSet σ)
    (xs ys : Frontier σ) :
    let a := collectNew domain visited xs
    let b := collectNew domain a.1 ys
    collectNew domain visited (xs ++ ys) = (b.1,a.2 ++ b.2) := by
  induction xs generalizing visited with
  | nil => simp [collectNew]
  | cons x xs ih =>
    obtain ⟨q,path⟩ := x
    rw [List.cons_append]
    by_cases known : visited.contains q
    · simp only [collectNew_visited_eq _ _ _ _ _ known]
      exact ih _
    by_cases inside : domain.contains q
    · simp only [collectNew_new_eq _ _ _ _ _ known inside]
      rw [ih,List.cons_append]
    · simp only [collectNew_outside_eq _ _ _ _ _ known inside]
      exact ih _

def level (domain : Std.HashSet σ) (succs : σ → Array σ) (stamp : W) :
    (σ → W) → Frontier σ → (σ → W) × Frontier σ
  | seen, [] => (seen,[])
  | seen, (q,path)::xs =>
    let first := enqueue domain 1 stamp seen (succs q).toList
    let rest := level domain succs stamp first.1 xs
    (rest.1,first.2.map (fun v => (v,v::path)) ++ rest.2)

private theorem level_correct (domain : Std.HashSet σ) (succs : σ → Array σ) (stamp : W)
    (seen : σ → W) (visited : Std.HashSet σ) (xs : Frontier σ) (ok : represents seen stamp visited) :
    let r := level domain succs stamp seen xs
    let bfs := bfsExpandLevel domain succs visited xs
    represents r.1 stamp bfs.1 ∧ r.2 = bfs.2 := by
  induction xs generalizing visited seen with
  | nil => exact ⟨ok,rfl⟩
  | cons x xs ih =>
    obtain ⟨q,path⟩ := x
    have step := collect_correct domain (parent := 1) (by decide) stamp seen visited path
      (succs q).toList ok
    obtain ⟨fresh,order⟩ := step
    obtain ⟨next,tail⟩ := ih _ _ fresh
    simp only [level,bfsExpandLevel,List.flatMap_cons,append_collect,order]
    exact ⟨next,congrArg (fun l => _ ++ l) tail⟩

/-- A queue consists of a current frontier followed by the newly
discovered suffix. Each row contributes its first discoveries in order.
A nonempty suffix becomes the next frontier. -/
inductive Search (domain : Std.HashSet σ) (succs : σ → Array σ)
    (target : σ → Bool) (stamp : W) : (σ → W) → Frontier σ → Option (List σ) → Prop
  | found {seen front q path}
      (hit : List.find? (fun p => target p.1) front = some (q,path)) :
      Search domain succs target stamp seen front (some path.reverse)
  | empty {seen front}
      (miss : List.find? (fun p => target p.1) front = none)
      (stop : (level domain succs stamp seen front).2 = []) :
      Search domain succs target stamp seen front none
  | next {seen front answer}
      (miss : List.find? (fun p => target p.1) front = none)
      (more : (level domain succs stamp seen front).2 ≠ [])
      (run : let r := level domain succs stamp seen front
             Search domain succs target stamp r.1 r.2 answer) :
      Search domain succs target stamp seen front answer

private theorem search_correct (domain : Std.HashSet σ) (succs : σ → Array σ)
    (target : σ → Bool) (stamp : W) (seen : σ → W) (visited : Std.HashSet σ)
    (inside : ∀ q, visited.contains q → domain.contains q) (front : Frontier σ)
    (ok : represents seen stamp visited) :
    Search domain succs target stamp seen front (bfsGo domain succs target visited inside front) := by
  induction visited, inside, front using bfsGo.induct domain succs target generalizing seen with
  | case1 visited inside front q path hit _ =>
    rw [bfsGo_found_eq _ _ _ _ _ _ _ _ hit]
    exact .found hit
  | case2 visited inside front miss v empty _ =>
    rw [bfsGo_expand_empty_eq _ _ _ _ _ _ miss _ empty]
    exact .empty miss ((level_correct domain succs stamp _ _ front ok).2.trans (congrArg Prod.snd empty))
  | case3 visited inside front miss hd tl _ eq order next _ _ ih =>
    rw [bfsGo_expand_cons_eq _ _ _ _ _ _ miss _ _ _ eq next]
    obtain ⟨same,match'⟩ := level_correct domain succs stamp _ _ front ok
    have shape := match'.trans order
    refine .next miss (by rw [shape];simp) ?_
    dsimp only
    rw [shape]
    exact ih _ same

theorem bfs_correct (domain : Std.HashSet σ) (succs : σ → Array σ)
    (starts : List σ) (target : σ → Bool) (stamp : W) (seen : σ → W)
    (fresh : ∀ q, seen q ≠ stamp) :
    let initial := enqueue domain 0 stamp seen starts
    Search domain succs target stamp initial.1 (initial.2.map (fun q => (q,[q])))
      (bfsFindPath domain succs starts target) := by
  obtain ⟨order,ok⟩ := seeds_correct domain stamp seen starts fresh
  intro initial
  unfold initial
  rw [order,bfsFindPath]
  exact search_correct _ _ _ _ _ _ _ _ ok

end GenericLasso.Interned.Path
