module

public import Correctness
public import Solution

/-!
A certificate checker for the two possible outcomes of an SCC traversal.
A successful traversal leaves a reverse topological order in the arena.
At a fixed rank, every internal edge must lack the same nonempty set of
marks. This rules out accepting cycles without trusting the DFS or doing
a second search. A failure only needs a path to an accepting closure.
-/
@[expose] public section

namespace GenericLasso.SCC
open GenericLace.Native GenericLasso.Packed GenericLasso.Fast
open Veil.LivenessMC

/-- Zero rank means that the vertex has no certificate. -/
abbrev Table := Array (Nat × Mask)

def entry (a : Table) (x : Vertex) : Nat × Mask := a[x.toNat]?.getD (0, 0)
def vertex (k : W) : Vertex := .ofNat 12 (k.toNat / 8)
def mask (k : W) : Mask := .ofNat 4 (k.toNat / 2^27)

def certifiedEdge (a : Table) (x : Vertex) (e : W) : Bool :=
  let y := vertex e
  decide (y ≠ 0 ∧ e = word y 0 (mask e) ∧ (entry a y).1 ≠ 0 ∧
    ((entry a y).1 < (entry a x).1 ∨
     (entry a y = entry a x ∧ (entry a x).2 ≠ 0 ∧ (entry a x).2 &&& mask e = (entry a x).2)))

def checkRanks (next : Adj) (roots : List W) (a : Table) : Bool :=
  roots.all (fun k => decide (vertex k ≠ 0 ∧ k = word (vertex k) 0 0 ∧
    (entry a (vertex k)).1 ≠ 0)) &&
  (List.range a.size).all (fun i =>
    let x := BitVec.ofNat 12 i
    (entry a x).1 == 0 || (next (word x 0 0)).all (certifiedEdge a x))

private def Below (a : Table) (x z : Vertex) (m : Mask) : Prop :=
  (entry a x).1 < (entry a z).1 ∨
    (entry a x = entry a z ∧ (entry a z).2 ≠ 0 ∧ (entry a z).2 &&& m = (entry a z).2)

private def Safe (a : Table) (k : W) : Prop :=
  ∃ x z m, k = word x z m ∧ x ≠ 0 ∧ (entry a x).1 ≠ 0 ∧
    ((z = 0 ∧ m = 0) ∨ Below a x z m)

private theorem Below.trans {a : Table} {x y z : Vertex} {m n : Mask}
    (prev : Below a x z m) (step : Below a y x n) : Below a y z (m &&& n) := by
  rcases prev with lt | ⟨eq, nz, sub⟩ <;> rcases step with lt' | ⟨eq', nz', sub'⟩
  · exact .inl (Nat.lt_trans lt' lt)
  · exact .inl (by rw [eq']; exact lt)
  · exact .inl (by rw [← eq]; exact lt')
  · refine .inr ⟨eq'.trans eq, nz, ?_⟩
    rw [← BitVec.and_assoc, sub, ← eq, sub']

variable {next : Adj} {roots : List W} {a : Table}

private theorem certified {x : Vertex} (ok : checkRanks next roots a = true)
    (known : (entry a x).1 ≠ 0) {e : W} (he : e ∈ next (word x 0 0)) :
    ∃ y n, e = word y 0 n ∧ y ≠ 0 ∧ (entry a y).1 ≠ 0 ∧ Below a y x n := by
  have bound : x.toNat < a.size := by
    apply Classical.byContradiction
    intro h
    simp [entry, Array.getElem?_eq_none (Nat.le_of_not_gt h)] at known
  simp only [checkRanks, Bool.and_eq_true] at ok
  have hd := List.all_eq_true.mp ok.2 x.toNat (List.mem_range.mpr bound)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq,
    known, false_or] at hd
  have edge := List.all_eq_true.mp hd e he
  simp only [certifiedEdge, decide_eq_true_eq] at edge
  exact ⟨_, _, edge.2.1, edge.1, edge.2.2⟩

private theorem reachable_safe (ok : checkRanks next roots a = true) {k : W}
    (h : Reach (rows next) roots k) : Safe a k := by
  induction h with
  | @root x hx =>
    simp only [checkRanks, Bool.and_eq_true] at ok
    have root := List.all_eq_true.mp ok.1 x hx
    simp only [decide_eq_true_eq] at root
    exact ⟨_, _, _, root.2.1, root.1, root.2.2, .inl ⟨rfl, rfl⟩⟩
  | step _ row mem ih =>
    obtain ⟨x, z, m, rfl, nz, known, inv⟩ := ih
    simp only [rows, current_word] at row
    split at row
    · contradiction
    split at row
    · rename_i start
      obtain ⟨rfl, rfl⟩ := (saved_zero ..).mp start
      cases row
      obtain ⟨e, he, mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨y, n, rfl, hy, kn, step⟩ := certified ok known he
      simp only [List.mem_cons, List.not_mem_nil, or_false, current_word, save] at mem
      rcases mem with rfl | rfl
      · exact ⟨_, _, _, rfl, hy, kn, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, _, rfl, hy, kn, .inr step⟩
    · rename_i track
      cases row
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      obtain ⟨y, n, rfl, hy, kn, step⟩ := certified ok known he
      have prev := inv.resolve_left (mt (saved_zero ..).mpr track)
      exact ⟨_, _, _, advance .., hy, kn, .inr (prev.trans step)⟩

theorem no_cycle (ok : checkRanks next roots a = true) :
    ¬ ∃ k, Reach (rows next) roots k ∧ rows next k = none := by
  rintro ⟨k, path, fail⟩
  obtain ⟨x, z, m, rfl, nz, _, inv⟩ := reachable_safe ok path
  have h : saved (word x z m) = current (word x z m) := by
    unfold rows at fail
    split at fail
    · assumption
    · split at fail <;> contradiction
  obtain ⟨rfl, rfl⟩ := (closed ..).mp h
  rcases inv with ⟨eq, _⟩ | lt | ⟨_, nz', sub⟩
  · exact nz eq
  · exact Nat.lt_irrefl _ lt
  · rw [show (0 : Mask) = 0#4 from rfl, BitVec.and_zero] at sub
    exact nz' sub.symm

def checkTail (next : Adj) (k : W) : List W → Bool
  | [] => (rows next k).isNone
  | y :: ys => match rows next k with
    | none => false
    | some row => decide (y ∈ row) && checkTail next y ys

def checkWalk (next : Adj) (roots : List W) : List W → Bool
  | [] => false
  | k :: ks => decide (k ∈ roots) && checkTail next k ks

private theorem checkedTail {k : W} {xs ys : List W}
    (path : Path (rows next) roots xs k) (h : checkTail next k ys = true) :
    ∃ z, Path (rows next) roots (xs ++ ys) z ∧ rows next z = none := by
  induction ys generalizing k xs with
  | nil =>
    simp only [checkTail, Option.isNone_iff_eq_none] at h
    exact ⟨_, by simpa using path, h⟩
  | cons y ys ih =>
    simp only [checkTail] at h
    split at h
    · contradiction
    · rename_i row
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using ih (.step path row h.1) h.2

theorem checkedWalk {xs : List W} (h : checkWalk next roots xs = true) :
    ∃ z, Path (rows next) roots xs z ∧ rows next z = none := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [checkWalk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact checkedTail (.root h.1) h.2

/-- Field six of each eight-word node stores the outstanding mask.
Field seven stores the component rank, which is positive on every closed node. -/
def ranks (words : Array W) : Table :=
  ((List.range (words.size / 8)).map fun i =>
    ((words[8*i+7]?.getD 0).toNat, mask (words[8*i+6]?.getD 0))).toArray

/-- Untrusted recovery may propose any walk. Check the actual edges,
the initial vertex, and the accepting closure before decoding it. -/
def report {σ : Type} (view : W → σ) (next : Adj) (roots : List W)
    (name : Lean.Name) (anchor : W) (table : Table) (walk : List W) :
    Option (Lasso.EmptinessResult σ) := do
  if anchor = 0 then
    guard (checkRanks next roots table)
    return .empty (table.filter (fun row => row.1 != 0)).size
  else
    guard (checkWalk next roots walk)
    let (stem, loop) ← witness view name walk
    return .nonEmpty stem loop

variable {ρ σ κ : Type} {m : LassoSpec.Model ρ σ κ} {good : Vertex → Prop}
    {init : Lean.Name → List W} {view : W → σ} {edges : Edges}

/-- Semantic contract of a checked result, with no requirement on DFS order,
state counts, rank numbering, or choice of counterexample. -/
theorem report_sound (spec : Solution m good init view next edges)
    (p : LivenessProperty ρ σ κ) (hp : p ∈ m.properties) (anchor : W) (table : Table)
    (walk : List W) (answer : Lasso.EmptinessResult σ)
    (h : report view next (init p.name) p.name anchor table walk = some answer) :
    m.Sound p answer := by
  by_cases success : anchor = 0#64
  · by_cases ok : checkRanks next (init p.name) table = true
    · simp [report, guard, success, ok] at h
      subst answer
      obtain ⟨_, _, _, semantic, impl⟩ := spec.task.properties p hp
      intro r run
      exact Classical.byContradiction fun violation =>
        no_cycle ok (impl.cycle.mpr (semantic.mp ⟨r, run, violation⟩))
    · simp [report, guard, success, ok] at h
  · by_cases ok : checkWalk next (init p.name) walk = true
    · obtain ⟨z, path, fail⟩ := checkedWalk ok
      obtain ⟨stem, loop, eq, ce⟩ := spec.decodes p hp walk z path fail
      simp [report, guard, success, ok, eq] at h
      subst answer
      exact ce
    · simp [report, guard, success, ok] at h

end GenericLasso.SCC
