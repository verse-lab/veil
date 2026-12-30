module

public import WitnessProbe
import all Lasso.SCC.StreettPrune

/-! Exact inputs to the assembly reconstruction for both first-pass and
restricted witnesses. Cyclic search sees retained, SCC-filtered rows.
Validation sees the unfiltered successor function. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ]

structure Snapshot (σ : Type u) (L : Type w) where
  cs : CompiledSpec σ L
  cycGraph : σ → Array σ
  succs : σ → Array σ
  edgeMarks : σ → σ → MarkSet
  starts : List σ
  wit : Array σ
  options : Array Nat
  anchor : σ

namespace Snapshot
variable (s : Snapshot σ L)

def component : Std.HashSet σ :=
  s.wit.foldl (init := Std.HashSet.emptyWithCapacity s.wit.size) fun h v => h.insert v

def extra : Array ((σ × σ) → Bool) :=
  s.options.foldl (init := #[]) fun tests o => tests ++ s.cs.optMarks[o]!

def labels (a b : σ) : MarkSet :=
  (Array.range s.extra.size).foldl (init := s.edgeMarks a b) fun h j =>
    if s.extra[j]! (a,b) then h.insert (s.cs.numMarks+j) else h

def count := s.cs.numMarks + s.extra.size

def graph : Graph σ :=
  ⟨s.component,sccSuccs s.cycGraph s.component,s.labels,s.anchor⟩

theorem filtered (a b : σ) (inside : b ∈ s.graph.succs a) : s.graph.scc.contains b := by
  exact (Array.mem_filter.mp inside).2

variable [LawfulBEq σ] [LawfulHashable σ]

def cycle := stitchCycleAt s.graph.scc s.graph.succs s.graph.labels s.count s.graph.anchor

theorem initial_edge :
    findAnyEdge s.graph.succs s.graph.scc = s.graph.firstSearch.bind fun path =>
      path.getLast?.bind fun a => (s.graph.succs a).toList.head?.map fun b => (a,b) :=
  s.graph.first_edge (fun a _ => s.filtered a)

variable [Inhabited σ]

def passes (stem loop : List σ) : Bool :=
  validLasso s.succs s.edgeMarks s.cs.numMarks s.starts stem loop &&
    s.cs.fairCycleOpts (cycleEdges loop)

def result (stem loop : List σ) (explored : Nat) : EmptinessResult σ :=
  if s.passes stem loop then .nonEmpty stem (s.anchor :: loop) else .empty explored

theorem result_eq (stem : List σ) (explored : Nat) :
    buildResult s.cs s.cycGraph s.succs s.edgeMarks s.starts s.wit s.options s.anchor stem explored =
      s.result stem s.cycle explored := by
  rw [buildResult,witnessCycle_eq]
  change (match s.cycle with
    | [] => EmptinessResult.empty explored
    | loop => s.result stem loop explored) = _
  cases s.cycle with
  | nil => simp [result,passes,validLasso]
  | cons => rfl

end Snapshot
end GenericLasso.Interned.Path.Stitch
