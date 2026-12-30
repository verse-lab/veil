module

public import Lasso.SCC.DijkstraSCC
import all Lasso.SCC.DijkstraSCC
import all Lasso.SCC.GenericDFS

/-! Inductive execution of Lasso's exact Dijkstra search. Live edges can
terminate immediately. The search stops before consuming any later edge
or root, keeping the source of the closing edge as the anchor. -/
@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Graph (σ : Type u) where
  succs : σ → Array σ
  marks : σ → σ → Std.HashSet Nat
  expand : σ → Array σ × Array (Std.HashSet Nat) × Array Nat
  count : Nat

abbrev Step (σ : Type u) := DFSStep σ Nat

variable {σ : Type u} (g : Graph σ)

def Graph.frame (q : σ) (pos acc : Nat) : Step σ :=
  ⟨q,pos,acc,(g.expand q).1,(g.expand q).2.1,(g.expand q).2.2,0⟩

def advance (f : Step σ) : Step σ := {f with idx := f.idx + 1}

variable [BEq σ] [Hashable σ]

abbrev Answer (σ : Type u) [BEq σ] [Hashable σ] :=
  Option (σ × List σ) × DijkstraAux σ

inductive Trace (answer : Answer σ) :
    List σ → DijkstraAux σ → List (Step σ) → Prop where
  | empty {a} (eq : answer = (none,a)) : Trace answer [] a []
  | skip {q roots a} (old : dijkstraGetStatus a q ≠ .unknown)
      (rest : Trace answer roots a []) : Trace answer (q::roots) a []
  | root {q roots a} (fresh : dijkstraGetStatus a q = .unknown)
      (rest : Trace answer roots (dijkstraPush a q (Std.HashSet.emptyWithCapacity 0)).1
        [g.frame q a.live.size 0]) : Trace answer (q::roots) a []
  | dead {roots a fs} {f : Step σ} (more : f.idx < f.succ.size)
      (known : dijkstraGetStatus a f.succ[f.idx] = .dead)
      (rest : Trace answer roots a (advance f::fs)) : Trace answer roots a (f::fs)
  | child {roots a fs} {f : Step σ} (more : f.idx < f.succ.size)
      (fresh : dijkstraGetStatus a f.succ[f.idx] = .unknown)
      (rest : Trace answer roots (dijkstraPush a f.succ[f.idx] f.succMarks[f.idx]!).1
        (g.frame f.succ[f.idx] a.live.size (marksToBitmask f.succMarks[f.idx]!) :: advance f::fs)) :
      Trace answer roots a (f::fs)
  | merge {roots a fs b} {f : Step σ} (more : f.idx < f.succ.size)
      (live : dijkstraGetStatus a f.succ[f.idx] = .live)
      (update : dijkstraUpdate g.count a f.succMarks[f.idx]! f.succ[f.idx] = (b,false))
      (rest : Trace answer roots b (advance f::fs)) : Trace answer roots a (f::fs)
  | hit {roots a fs b} {f : Step σ} (more : f.idx < f.succ.size)
      (live : dijkstraGetStatus a f.succ[f.idx] = .live)
      (update : dijkstraUpdate g.count a f.succMarks[f.idx]! f.succ[f.idx] = (b,true))
      (eq : answer = (some (f.state,((f::fs).map (·.state)).reverse),b)) :
      Trace answer roots a (f::fs)
  | pop {roots a fs} {f : Step σ} (endRow : ¬ f.idx < f.succ.size)
      (rest : Trace answer roots (dijkstraPop a f.pos).1 fs) : Trace answer roots a (f::fs)

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

def Graph.result (roots : List σ) : Answer σ :=
  genericDFS (dijkstraOps g.count) g.succs g.marks g.expand roots dijkstraInitAux

def Continue (answer : Answer σ) (roots : List σ) : Answer σ → Prop
  | (none,a) => Trace g answer roots a []
  | (some hit,a) => answer = (some hit,a)

omit [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ] in
theorem dfs_trace (answer : Answer σ) (roots : List σ) :
    ∀ a fs r, dfsGo (dijkstraOps g.count) g.succs g.marks g.expand a fs = some r →
      Continue g answer roots r → Trace g answer roots a fs := by
  refine dfsGo.partial_correctness (dijkstraOps g.count) g.succs g.marks g.expand
    (fun a fs r => Continue g answer roots r → Trace g answer roots a fs) ?_
  intro run ih a fs r hr next
  cases fs with
  | nil =>
    cases hr
    exact next
  | cons f fs =>
    by_cases h : f.idx < f.succ.size
    · simp only [h, dite_true, dijkstraOps] at hr
      cases st : dijkstraGetStatus a f.succ[f.idx] with
      | dead =>
        rw [st] at hr
        exact .dead h st (ih _ _ r hr next)
      | unknown =>
        rw [st] at hr
        exact .child h st (ih _ _ r hr next)
      | live =>
        rw [st] at hr
        rcases update : dijkstraUpdate g.count a f.succMarks[f.idx]! f.succ[f.idx] with ⟨b,hit⟩
        rw [update] at hr
        cases hit with
        | false => exact .merge h st update (ih _ _ r hr next)
        | true =>
          cases hr
          exact .hit h st update next
    · simp only [h,dite_false,dijkstraOps] at hr
      have pop : (dijkstraPop a f.pos).2 = false := by
        unfold dijkstraPop
        split
        · rfl
        split <;> rfl
      rw [pop] at hr
      exact .pop h (ih _ _ r hr next)

theorem Graph.trace (roots : List σ) (coherent : ExpandCoherent g.succs g.marks g.expand)
    (finite : FiniteReach roots g.succs) :
    Trace g (g.result roots) roots dijkstraInitAux [] := by
  let ops := dijkstraOps (State := σ) g.count
  let lawful := dijkstraLawful (State := σ) g.count
  have work (xs : List σ) (a : DijkstraAux σ) (wf : DijkstraWellFormed a)
      (covered : xs ⊆ roots) (r : Answer σ)
      (result : genericDFSGo ops g.succs g.marks g.expand xs a = some r) :
      Trace g r xs a [] := by
    induction xs generalizing a r with
    | nil =>
      rw [genericDFSGo.eq_def] at result
      cases result
      exact .empty rfl
    | cons q xs ih =>
      have tail : xs ⊆ roots := fun v h => covered (List.mem_cons_of_mem _ h)
      rw [genericDFSGo.eq_def] at result
      dsimp only at result
      by_cases h : ops.getStatus a q = .unknown
      · simp only [h] at result
        have start := dijkstraOps_root_ne_none g.count g.succs g.marks g.expand coherent roots finite
          a q (.base (covered List.mem_cons_self)) wf h
        obtain ⟨⟨found,b⟩,run⟩ := Option.ne_none_iff_exists'.mp start
        have first : dfsFromRoot ops g.succs g.marks g.expand a q = (found,b) := by
          unfold dfsFromRoot
          dsimp only [ops,dijkstraOps]
          erw [run]
          rfl
        have wf' := dfsFromRoot_wellFormed_total ops g.succs g.marks g.expand lawful a q wf h
        rw [first] at wf' result
        apply Trace.root h
        refine dfs_trace g _ xs _ _ _ run ?_
        cases found with
        | none => exact ih b wf' tail _ result
        | some => cases result; rfl
      · apply Trace.skip h
        cases status : ops.getStatus a q with
        | unknown => contradiction
        | dead | live => rw [status] at result; exact ih a wf tail _ result
  obtain ⟨r,h⟩ := Option.ne_none_iff_exists'.mp
    (genericDFSGo_ne_none ops g.succs g.marks g.expand roots dijkstraInitAux)
  change Trace g (genericDFS ops g.succs g.marks g.expand roots dijkstraInitAux) _ _ _
  rw [genericDFS,h]
  exact work roots _ dijkstraWellFormed_init (List.Subset.refl _) r h

end GenericLasso.Interned.Cross
