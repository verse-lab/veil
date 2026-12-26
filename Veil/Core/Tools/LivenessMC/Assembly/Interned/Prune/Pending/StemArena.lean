module

public import StemDomain
public import PassBudget
public import Lasso.InternNat.Correct
import all Lasso.InternNat.Check
import Lean

/-! No extra coverage hypothesis about the final snapshot is needed.
The finite domain supplied to the initial DFS is already sufficient for
reconstructing a restricted witness's stem after all the rechecks. -/
@[expose] public section

namespace GenericLasso.Interned.Prune
open Lasso Lasso.InternNat

variable {α : Type u} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    {σ : Type v} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

theorem bfs_snapshot_closed (sysStep : LSys.StepFn α σ) (tgba : TGBA α)
    (wf : tgba.WellFormed) (dss : List (List (NNF.FairDisjunct α)))
    (ids : List Nat) (cs : CompiledSpec Vertex (Std.HashSet α))
    (spec : cs = CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => (#[],∅)) dss))
    (st middle last : St (IdTable σ)) (aux : StreettAuxF Vertex)
    (indexed : st.table.Indexed) (initial : ∀ i ∈ ids, i < st.table.states.size)
    (firstRun : streettRunM cs 0 (expand (internSys sysStep) tgba cs)
      (TGBAProduct.initialStates tgba ids) st = some (none,aux,middle))
    {result count}
    (pruneRun : pruneLoopM cs (fun m r q => keptExpand (internSys sysStep) tgba cs m r q)
      (aux.live.size + aux.dead.size) aux.pending.toList middle = some (result,count,last))
    (keys : List Vertex) (allowed : TGBAProduct.initialStates tgba ids ⊆ keys)
    (closed : ∀ m q, q ∈ keys → ∀ v ∈ (expand (internSys sysStep) tgba cs m q).1.val.1, v ∈ keys)
    (goal : Vertex → Bool) :
    let succs := TGBAProduct.getSuccessorsOfStep tgba (last.snapshot (internSys sysStep))
    let starts := TGBAProduct.initialStates tgba ids
    bfsFindPath (Std.HashSet.ofList keys) succs starts goal = bfsFindPath aux.dead succs starts goal := by
  let starts := TGBAProduct.initialStates tgba ids
  have good : ∀ q ∈ starts, q.1 < st.table.states.size := by
    intro q hq
    obtain ⟨i,hi,rest⟩ := List.mem_flatMap.mp hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp rest
    exact initial i hi
  obtain ⟨indexed',growth,valid,exactRun⟩ := streettRunM_lockstep sysStep cs 0
    (expand_ok sysStep tgba cs) starts st _ firstRun indexed good
  obtain ⟨final,ext,_⟩ := pruneLoopM_lockstep sysStep tgba cs _ _ middle _ pruneRun indexed'
    (fun c hc v hv => valid.pending c (Array.mem_def.mpr hc) v hv)
  have same : SameShape cs (CompiledSpec.of (streettRSpecOfStep tgba (snap sysStep last.table) dss)) := by
    rw [spec]
    exact sameShape_of _ _ rfl rfl
  have finite := snap_finiteReach sysStep final ids (fun i hi =>
    Nat.le_trans (Nat.le_of_lt (initial i hi)) (growth.trans ext).size_le)
  have dead := streettRunP_none_dead tgba wf (snap sysStep last.table) dss ids finite
    (aux:=aux) (by
      rw [← same.streettRunP,← same.expandWithOptsOfStep]
      exact exactRun last.table final ext)
  have cover := Budget.dead_subset keys cs 0 _ closed starts st _ allowed firstRun
  refine bfs_reachable (fun q hq => ?_) dead goal
  exact Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr (cover _ (dead q hq)))

open Lean in
run_meta do
  let used ← collectAxioms ``bfs_snapshot_closed
  unless used.all (#[``propext,``Classical.choice,``Quot.sound].contains ·) do
    throwError "Unexpected axioms in bfs_snapshot_closed: {used}"
  IO.println s!"bfs_snapshot_closed uses {used}"

end GenericLasso.Interned.Prune
