module

public import WitnessSteps
import all Lasso.SCC.WitnessExtraction
import all Kraken.Separation

/-! A selected marked edge is retained by address for the subsequent
stitch step. With no marks, the same BFS can instead test all SCC roots
in the exact order used by `findAnyEdge`. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u}

def selectedAt (p : W) (n k : Nat) := endAt p (n-k) 24

theorem row_edge {xs : List σ} {i : Nat} {b : σ} (ptr : σ → W) (mark : σ → MarkSet)
    (p : W) (hit : xs[i]? = some b) :
    ∃ R, row ptr mark p xs =
      (Stitch.Edge.mk (endAt p i 24) (ptr b) (lo (mark b)) (hi (mark b))).atMem ⋆ R := by
  induction xs generalizing i p with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      have eq : x = b := by simpa using hit
      subst x
      exact ⟨row ptr mark (p+24) xs,by simp [row,Stitch.Edge.atMem,endAt,sep_assoc]⟩
    | succ i =>
      obtain ⟨R,tail⟩ := ih (i := i) (p+24) (by simpa using hit)
      refine ⟨wordAt p (ptr x) ⋆ (wordAt (p+8) (lo (mark x)) ⋆ (wordAt (p+16) (hi (mark x)) ⋆ R)),?_⟩
      rw [row,tail,endAt_succ];ac_rfl

def probe {σ : Type u} (mark : σ → MarkSet) (need : MarkSet) (xs : List σ)
    (p src dst : W) : W × Nat :=
  if dst = 0 then
    if src = 0 then (p,xs.length)
    else (selectedAt p xs.length (suffix mark need xs),suffix mark need xs)
  else (p,if src = dst then 1 else 0)

variable [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

namespace Stitch.Graph

variable (g : Graph σ)

def hasRow (a : σ) : Bool := (g.succs a).toList.head?.isSome

def firstSearch := bfsFindPath g.scc (fun _ => #[]) g.scc.toList g.hasRow

private theorem seed_probe (domain : Std.HashSet σ) (xs : List σ)
    (inside : ∀ a ∈ xs, domain.contains a)
    (pred : σ → Bool) :
    bfsFindPath domain (fun _ => #[]) xs pred = (xs.find? pred).map (fun v => [v]) := by
  have work := bfs_correct domain (fun _ => #[]) xs pred 1 (fun _ => 0) (by intro;decide)
  have filter : xs.filter domain.contains = xs := List.filter_eq_self.mpr inside
  dsimp only at work
  rw [(seeds domain 1 (fun _ => 0) xs).1,filter] at work
  have order : (xs.map (fun v => (v,[v]))).find? (fun p => pred p.1) =
      (xs.find? pred).map (fun v => (v,[v])) := by
    rw [List.find?_map];rfl
  have empty (seen : σ → W) (front : Frontier σ) :
      (level domain (fun _ => #[]) 1 seen front).2 = [] := by
    induction front with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨q,path⟩ := x
      rw [level];exact ih
  generalize bfsFindPath domain (fun _ => #[]) xs pred = result at work ⊢
  cases work with
  | found hit =>
    rw [order] at hit
    cases eq : xs.find? pred <;> simp [eq] at hit
    obtain ⟨rfl,rfl⟩ := hit
    simp
  | empty miss =>
    rw [order] at miss
    cases eq : xs.find? pred <;> simp [eq] at miss ⊢
  | next miss more => exact (more (empty _ _)).elim

theorem first_edge (filtered : ∀ a ∈ g.scc, ∀ b ∈ g.succs a, g.scc.contains b) :
    findAnyEdge g.succs g.scc = g.firstSearch.bind fun path =>
      path.getLast?.bind fun a => (g.succs a).toList.head?.map fun b => (a,b) := by
  have inside : ∀ a ∈ g.scc.toList, g.scc.contains a := by simp
  rw [firstSearch,seed_probe _ _ inside,findAnyEdge]
  generalize g.scc.toList = xs at inside ⊢
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail : ∀ x ∈ xs, g.scc.contains x := fun x h => inside _ (List.mem_cons_of_mem _ h)
    have ih := ih tail
    have mem := Std.HashSet.mem_iff_contains.mpr (inside a List.mem_cons_self)
    have first : (g.succs a).toList.find? g.scc.contains = (g.succs a).toList.head? := by
      cases eq : (g.succs a).toList with
      | nil => rfl
      | cons b bs =>
        have hb : b ∈ g.succs a := by simpa using (show b ∈ (g.succs a).toList by rw [eq];simp)
        simp [filtered a mem b hb]
    have test : g.hasRow a = (g.succs a).toList.head?.isSome := rfl
    rw [List.findSome?_cons,List.find?_cons,first,test]
    cases chosen : (g.succs a).toList.head? with
    | none => exact ih
    | some b => simp [chosen]

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem marked_probe (ptr : σ → W) (a : σ) (need : MarkSet) (fit : Fits need)
    (inside : ∀ b ∈ g.succs a, g.scc.contains b) (nz : ptr a ≠ 0)
    (short : (g.succs a).toList.length < 2 ^ 64) (p : W) :
    let xs := (g.succs a).toList
    let r := probe (g.labels a) need xs p (ptr a) 0
    ((BitVec.ofNat 64 r.2 ≠ 0) ↔ (g.pick need a).isSome) ∧
    ∀ b, g.pick need a = some b →
      ∃ R, row ptr (g.labels a) p xs = (edgeAt g ptr a b r.1).atMem ⋆ R := by
  intro xs r
  let k := suffix (g.labels a) need xs
  have eq : r = (selectedAt p xs.length k,k) := by simp only [r,probe,ite_true,ite_eq_right nz,k]
  have select : xs[xs.length-k]? = g.pick need a :=
    Path.pick g.succs g.labels g.scc need a fit inside
  rw [eq]
  constructor
  · rw [←select]
    have lim : k ≤ xs.length := bound _ _ _
    have room : xs.length < 2^64 := short
    have small : k < 2^64 := by omega
    generalize k = n at lim small ⊢
    cases n with
    | zero => simp
    | succ k =>
      rw [List.getElem?_eq_getElem (by omega)]
      exact iff_of_true (Scan.length_ne _ small) rfl
  · intro b hit
    exact row_edge ptr (g.labels a) p (select.trans hit)

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem any_probe (a : σ) (short : (g.succs a).toList.length < 2 ^ 64) (p : W) :
    let xs := (g.succs a).toList
    let r := probe (g.labels a) ∅ xs p 0 0
    (BitVec.ofNat 64 r.2 ≠ 0 ↔ g.hasRow a) ∧ r.1 = p := by
  intro xs r
  simp only [r,probe,ite_true,hasRow]
  unfold xs
  cases eq : (g.succs a).toList with
  | nil => simp
  | cons b bs =>
    rw [eq] at short
    exact ⟨iff_of_true (Scan.length_ne _ short) rfl,trivial⟩

end Stitch.Graph

omit [Hashable σ] [LawfulHashable σ] in
theorem equal_probe (ptr : σ → W) (a b : σ) (eq : ptr a = ptr b ↔ a = b) (nz : ptr b ≠ 0) :
    let r := probe (fun _ : σ => ∅) ∅ [] 0 (ptr a) (ptr b)
    BitVec.ofNat 64 r.2 ≠ 0 ↔ a == b := by
  simp only [probe,ite_eq_right nz,eq,beq_iff_eq]
  by_cases same : a = b
  · simp [same]
  · simp [same,mt eq.mp same]

end GenericLasso.Interned.Path
