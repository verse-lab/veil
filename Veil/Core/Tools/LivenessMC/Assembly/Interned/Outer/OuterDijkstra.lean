module

public import OuterCross
public import WitnessBuilder
import all Lasso.SCC.DijkstraSCC
import all Lasso.SCC.GenericDFS
import all Lasso.SCC.WitnessExtraction

/-! Composition at the Dijkstra return point. An accepting UPDATE
selects the actual top open range. The path builder reads only rows
of that range. No witness or successor table is passed as input. -/

@[expose] public section

namespace GenericLasso.Interned.Outer.Cross.Task
open Lasso GenericLace.Native GenericLasso.Interned.Path.Stitch

variable {σ : Type u} [BEq σ] [Hashable σ] (t : Task σ)

abbrev Answer (σ : Type u) [BEq σ] [Hashable σ] :=
  Option (σ × List σ) × DijkstraAux σ

def graph (aux : DijkstraAux σ) (anchor : σ) : Graph σ :=
  ⟨dijkstraSccHint aux, sccSuccs t.succs (dijkstraSccHint aux), t.marks, anchor⟩

variable [LawfulBEq σ] [LawfulHashable σ]

def search : Answer σ :=
  genericDFS (dijkstraOps t.count) t.succs t.marks t.expand t.starts dijkstraInitAux

def cycle (aux : DijkstraAux σ) (anchor : σ) : List σ :=
  let g := t.graph aux anchor
  stitchCycleAt g.scc g.succs g.labels t.count g.anchor

variable {t} {aux : DijkstraAux σ} {anchor : σ} {stem : List σ}

theorem empty (run : t.search = (none,aux)) :
    t.result = .empty (aux.live.size + aux.dead.size) := by
  unfold result dijkstraCheck checkWithWitness
  rw [show genericDFS (dijkstraOps t.count) t.succs t.marks t.expand t.starts
      (dijkstraOps t.count).initAux = (none,aux) from run]
  rfl

variable [Inhabited σ]

theorem accepted (valid : t.Valid) (run : t.search = (some (anchor,stem),aux)) :
    anchor ∈ (t.graph aux anchor).scc ∧ t.cycle aux anchor ≠ [] ∧
    t.result = .nonEmpty stem (anchor :: t.cycle aux anchor) := by
  have work : genericDFS (dijkstraOps t.count) t.succs t.marks t.expand t.starts
      (dijkstraOps t.count).initAux = (some (anchor,stem),aux) := run
  obtain ⟨conn,covers,inside,hs,head,edges,last⟩ :=
    dijkstra_genericDFS_found_acceptingSCC t.count t.succs t.marks t.expand
      valid.coherent t.starts valid.bound valid.finite anchor stem (by rw [work])
  rw [work] at conn covers inside
  obtain ⟨ac,_,eq⟩ := stitchCycleAt_toTAcceptingCycle conn covers inside hs head edges last
  have nonempty : t.cycle aux anchor ≠ [] := by
    have same : ac.cycle = t.cycle aux anchor := eq
    rw [←same]
    exact fun h => absurd (h ▸ ac.cycle_nonempty) (by simp)
  refine ⟨inside,nonempty,?_⟩
  unfold result dijkstraCheck checkWithWitness
  rw [work]
  simp only [checkWithWitness_sccSuccs_eq t.succs ((dijkstraOps t.count).sccHint aux)]
  change (match t.cycle aux anchor with
    | [] => EmptinessResult.empty (aux.live.size + aux.dead.size)
    | _ => EmptinessResult.nonEmpty stem (anchor :: t.cycle aux anchor)) = _
  split
  · contradiction
  · rfl

/-- Only the graph representation and machine bounds are caller data. -/
structure Storage (t : Task σ) (aux : DijkstraAux σ) where
  ptr : σ → W
  unique : ∀ a ∈ dijkstraSccHint aux, ∀ b ∈ dijkstraSccHint aux, ptr a = ptr b ↔ a = b
  nonzero : ∀ a ∈ dijkstraSccHint aux, ptr a ≠ 0
  degree : ∀ a ∈ dijkstraSccHint aux, (t.succs a).size < 2 ^ 64
  p : W
  cursor : p+144 ≠ 0
  roots : W
  queue : W
  gen : W
  base : W

def Storage.network (s : Storage t aux) (inside : anchor ∈ (t.graph aux anchor).scc) :
    Network σ where
  g := t.graph aux anchor
  ptr := s.ptr
  inside := inside
  filtered := fun _ _ _ edge => (Array.mem_filter.mp edge).2
  degree := by
    intro a h
    simp only [graph,sccSuccs,Array.length_toList]
    exact Nat.lt_of_le_of_lt Array.size_filter_le (s.degree a h)
  unique := s.unique
  nonzero := s.nonzero
  p := s.p
  cursor := s.cursor
  roots := s.roots
  queue := s.queue
  gen := s.gen
  base := s.base

end GenericLasso.Interned.Outer.Cross.Task
