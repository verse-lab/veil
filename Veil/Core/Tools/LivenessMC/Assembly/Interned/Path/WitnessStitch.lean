module

public import WitnessSearch
import all Lasso.SCC.WitnessExtraction

/-! Reconstruction after the accepting SCC is selected. In the marked
case each BFS chooses an edge satisfying at least one outstanding mark.
The last search connects back to the anchor. With no marks Lasso instead
selects the first edge, then makes two connecting searches. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso

def required (n : Nat) := Std.HashSet.ofList (List.range n)

def remove (need labels : MarkSet) := need.filter (fun m => !labels.contains m)

def clearWord (mask labels : W) := mask ^^^ (labels &&& mask)

def Fits (marks : MarkSet) := ∀ i ∈ marks, i < 128

theorem mem_required (n i : Nat) : i ∈ required n ↔ i < n := by
  simp [required,Std.HashSet.mem_ofList]

theorem mem_remove (x y : MarkSet) (i : Nat) : i ∈ remove x y ↔ i ∈ x ∧ i ∉ y := by
  simp [remove,Std.HashSet.mem_filter,Std.HashSet.get_eq]

theorem required_fits {n : Nat} (fit : n ≤ 128) : Fits (required n) :=
  fun _ h => Nat.lt_of_lt_of_le ((mem_required _ _).mp h) fit

theorem Fits.remove {x : MarkSet} (fit : Fits x) (y : MarkSet) : Fits (Stitch.remove x y) :=
  fun i h => fit i ((mem_remove _ _ _).mp h).1

theorem clear_low (x y : MarkSet) : clearWord (lo x) (lo y) = lo (remove x y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [clearWord,lo,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_ofNat,
    decide_eq_true lt,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp [testBit_marksToBitmask,mem_remove]

theorem clear_high (x y : MarkSet) : clearWord (hi x) (hi y) = hi (remove x y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [clearWord,hi,BitVec.getLsbD_xor,BitVec.getLsbD_and,BitVec.getLsbD_ofNat,
    decide_eq_true lt,Bool.true_and,Nat.testBit_shiftRight]
  apply Bool.eq_iff_iff.mpr
  simp [testBit_marksToBitmask,mem_remove]

theorem empty_iff (x : MarkSet) (fit : Fits x) :
    lo x ||| hi x = 0 ↔ x.isEmpty := by
  have some := overlap_iff x x fit
  rw [overlap,BitVec.and_self,BitVec.and_self] at some
  simp only [List.any_eq_true,Std.HashSet.mem_toList,←Std.HashSet.mem_iff_contains,
    and_self,←Std.HashSet.isEmpty_eq_false_iff_exists_mem] at some
  cases eq : x.isEmpty <;> simp [eq] at some ⊢ <;> exact some

theorem initial_empty (n : Nat) : (required n).isEmpty ↔ n = 0 := by
  rw [Std.HashSet.isEmpty_iff_forall_not_mem]
  simp only [mem_required]
  constructor
  · intro h; specialize h 0;omega
  · rintro rfl i; omega

variable {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

structure Graph (σ : Type u) [BEq σ] [Hashable σ] where
  scc : Std.HashSet σ
  succs : σ → Array σ
  labels : σ → σ → MarkSet
  anchor : σ

inductive Request (σ : Type u)
  | first
  | seek (cur : σ) (need : MarkSet)
  | link (a b : σ)
  | close (cur : σ)

namespace Graph

variable (g : Graph σ)

def beginAt (n : Nat) : Request σ :=
  if n = 0 then .first else .seek g.anchor (required n)

def next (cur : σ) (need : MarkSet) : Request σ :=
  if need.isEmpty then .close cur else .seek cur need

def pick (need : MarkSet) (a : σ) := pickMarkedNext g.succs g.labels g.scc need a
def bfs (cur : σ) (need : MarkSet) :=
  bfsFindPath g.scc g.succs [cur] fun a => (g.pick need a).isSome

/-- Each constructor consumes precisely one search response. The list
includes the final repeated endpoint, which the caller drops once. -/
inductive Route : Request σ → List σ → Prop
  | absent (no : findAnyEdge g.succs g.scc = none) : Route .first []
  | first {a b path} (edge : findAnyEdge g.succs g.scc = some (a,b))
      (rest : Route (.link a b) path) : Route .first path
  | link {a b path} (rest : Route (.close b) path) :
      Route (.link a b) (connector g.scc g.succs g.anchor a ++ path)
  | close {cur} : Route (.close cur) (connector g.scc g.succs cur g.anchor)
  | fail {cur need} (fit : Fits need) (no : g.bfs cur need = none) :
      Route (.seek cur need) []
  | edge {cur need path a b rest} (fit : Fits need)
      (hit : g.bfs cur need = some path)
      (last : path.getLast? = some a)
      (choice : g.pick need a = some b)
      (tail : Route (next b (remove need (g.labels a b))) rest) :
      Route (.seek cur need) (path ++ rest)

private theorem marked (cur : σ) (need : MarkSet) (fit : Fits need) :
    g.Route (next cur need) (buildCycleFrom g.scc g.succs g.labels g.anchor cur need) := by
  induction cur, need using buildCycleFrom.induct g.scc g.succs g.labels with
  | case1 cur need empty =>
    rw [next,ite_eq_left empty,buildCycleFrom,dite_eq_left empty]
    exact .close
  | case2 cur need more miss =>
    rw [next,ite_eq_right more,buildCycleFrom,dite_eq_right more,miss]
    exact .fail fit miss
  | case3 cur need more path hit bad =>
    obtain ⟨ne,_⟩ := bfsFindPath_sound _ _ _ _ _ hit
    simp [ne] at bad
  | case4 cur need more path hit a last bad =>
    obtain ⟨ne,_,yes,_⟩ := bfsFindPath_sound _ _ _ _ _ hit
    have eq : path.getLast ne = a := by simpa [List.getLast?_eq_some_getLast ne] using last
    simp [eq,bad] at yes
  | case5 cur need more path hit a last b choice ih =>
    rw [next,ite_eq_right more,buildCycleFrom,dite_eq_right more]
    simp only [hit,last]
    split
    · rename_i none;rw [choice] at none;contradiction
    rename_i c eq
    rw [choice,Option.some.injEq] at eq
    subst c
    exact .edge fit hit last choice (ih (fit.remove _))

theorem route (n : Nat) (fit : n ≤ 128) :
    ∃ path, g.Route (g.beginAt n) path ∧
      path.dropLast = stitchCycleAt g.scc g.succs g.labels n g.anchor := by
  rw [stitchCycleAt,beginAt]
  by_cases zero : n = 0
  · rw [ite_eq_left zero,ite_eq_left zero]
    cases eq : findAnyEdge g.succs g.scc with
    | none => exact ⟨[],.absent eq,rfl⟩
    | some edge =>
      obtain ⟨a,b⟩ := edge
      exact ⟨_,.first eq (.link .close),rfl⟩
  rw [ite_eq_right zero,ite_eq_right zero]
  have work := g.marked g.anchor (required n) (required_fits fit)
  rw [next,ite_eq_right (mt (initial_empty n).mp zero)] at work
  exact ⟨_,work,rfl⟩

end Graph
end GenericLasso.Interned.Path.Stitch
