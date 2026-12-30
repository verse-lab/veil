module

public import StemDomain
public import Lasso.InternNat.Lockstep
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP

/-! The initial Streett pass need not keep its dead bitmap intact during
rechecks. The later snapshot agrees on all previously expanded rows,
so BFS restricted to any ambient arena covering those reachable vertices
returns exactly the stem used by the interned checker. -/
@[expose] public section

namespace GenericLasso.Interned.Prune
open Lasso Lasso.InternNat

variable {α : Type u} [BEq α] [Hashable α]

theorem bfs_shipped (tgba : TGBA α) (step : LSys.StepFn α Nat)
    (dss : List (List (NNF.FairDisjunct α))) (starts : List Vertex)
    (aux : StreettAuxF Vertex)
    (run : let cs := CompiledSpec.of (streettRSpecOfStep tgba step dss)
      streettRunP cs 0 (TGBAProduct.expandWithOptsOfStep tgba step cs) starts = (none,aux))
    (arena : Std.HashSet Vertex)
    (cover : ∀ q, Reachable starts (TGBAProduct.getSuccessorsOfStep tgba step) q → q ∈ arena)
    (goal : Vertex → Bool) :
    bfsFindPath arena (TGBAProduct.getSuccessorsOfStep tgba step) starts goal =
      bfsFindPath aux.dead (TGBAProduct.getSuccessorsOfStep tgba step) starts goal := by
  let cs := CompiledSpec.of (streettRSpecOfStep tgba step dss)
  let succs := TGBAProduct.getSuccessorsOfStep tgba step
  let rows := TGBAProduct.expandWithOptsOfStep tgba step cs
  let marks := TGBAProduct.edgeMarks tgba (fun i => (step i).1) (fun i => (step i).2)
  have wf : cs.WF := CompiledSpec.of_wf _
  have ok : ExpandCoherent succs marks rows :=
    TGBAProduct.expandWithOpts_coherent tgba (fun i => (step i).1) (fun i => (step i).2) cs
  have bits : cs.numOptions ≠ 0 → ∀ q, (rows q).2.2 = (succs q).map fun t => cs.edgeBits (q,t) :=
    TGBAProduct.expandWithOpts_bits tgba (fun i => (step i).1) (fun i => (step i).2) cs wf
      (fun r => TGBAProduct.keptSuccsOfStep_eq' tgba step r)
  have result := streettRunF_eq cs wf 0 succs marks rows rows ok ok bits starts
  rw [← streettRunP_eq,run] at result
  have finite : FiniteReach starts succs :=
    ⟨arena.toList,fun q hq => Std.HashSet.mem_toList.mpr (cover _ hq)⟩
  have dead := streettRun_none_dead (curRegions:=0) cs wf succs marks rows ok starts finite
    (by rw [← result]; rfl)
  rw [← result] at dead
  exact bfs_reachable cover dead goal

variable {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

/-- The two runs are the actual state-threading calls made by checkSplit.
The ambient domain need only contain the reachable product vertices of
the final snapshot. Neither a saved copy of the old dead set nor a first
pass over the final table is required. -/
theorem bfs_snapshot (sysStep : LSys.StepFn α σ) (tgba : TGBA α)
    (dss : List (List (NNF.FairDisjunct α))) (starts : List Vertex)
    (cs : CompiledSpec Vertex (Std.HashSet α))
    (spec : cs = CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => (#[],∅)) dss))
    (st middle last : St (IdTable σ)) (aux : StreettAuxF Vertex)
    (indexed : st.table.Indexed) (initial : ∀ q ∈ starts, q.1 < st.table.states.size)
    (firstRun : streettRunM cs 0 (expand (internSys sysStep) tgba cs) starts st =
      some (none,aux,middle))
    {result count}
    (pruneRun : pruneLoopM cs (fun m r q => keptExpand (internSys sysStep) tgba cs m r q)
      (aux.live.size + aux.dead.size) aux.pending.toList middle = some (result,count,last))
    (arena : Std.HashSet Vertex)
    (cover : ∀ q, Reachable starts
      (TGBAProduct.getSuccessorsOfStep tgba (last.snapshot (internSys sysStep))) q → q ∈ arena)
    (goal : Vertex → Bool) :
    let succs := TGBAProduct.getSuccessorsOfStep tgba (last.snapshot (internSys sysStep))
    bfsFindPath arena succs starts goal = bfsFindPath aux.dead succs starts goal := by
  obtain ⟨indexed',_,valid,exactRun⟩ := streettRunM_lockstep sysStep cs 0
    (expand_ok sysStep tgba cs) starts st _ firstRun indexed initial
  obtain ⟨final,ext,_⟩ := pruneLoopM_lockstep sysStep tgba cs _ _ middle _ pruneRun indexed'
    (fun c hc v hv => valid.pending c (Array.mem_def.mpr hc) v hv)
  have same : SameShape cs (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep last.table) dss)) := by
    rw [spec]
    exact sameShape_of _ _ rfl rfl
  refine bfs_shipped tgba (snap sysStep last.table) dss starts aux ?_ arena cover goal
  dsimp only
  rw [← same.streettRunP,← same.expandWithOptsOfStep]
  exact exactRun last.table final ext

end GenericLasso.Interned.Prune
