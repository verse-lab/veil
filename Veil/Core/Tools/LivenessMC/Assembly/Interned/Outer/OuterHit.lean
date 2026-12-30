module

public import OuterWitness
public import OuterFair
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table
import all Lasso.SCC.StreettPrune
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP
import all Lasso.Fairness.StreettOptsProduct

/-! On a genuine find the final snapshot is enough to reconstruct
the counterexample. An out-of-range system identifier only stutters
at itself, so no path to a real anchor can pass through that sentinel. -/

@[expose] public section

namespace GenericLasso.Interned.Outer
open Lasso Lasso.InternNat

def Validated (valid : Vertex → Prop) (n : Nat) : Option Request → Prop
  | none => True
  | some q => Witness.Accepted valid (q.build n)

namespace Witness
variable {σ : Type v} [BEq σ] [Hashable σ] (sys : LSys.StepFn Nat σ)
    (t : IdTable σ) (a : TGBA Nat)

private theorem predecessor (s v : Vertex)
    (edge : v ∈ TGBAProduct.getSuccessors a (fun i => (snap sys t i).1)
        (fun i => (snap sys t i).2) s)
    (valid : v.1 < t.states.size) : s.1 < t.states.size := by
  obtain ⟨step,mem,_,_,_,target,_⟩ := (TGBAProduct.getSuccessors_mem_iff _ _ _).mp edge
  by_cases h : s.1 < t.states.size
  · exact h
  simp [LSys.totalize, snap, internSys, h] at mem
  rw [mem] at target
  change s.1 = v.1 at target
  exact target.symm ▸ valid

variable [LawfulBEq σ] [LawfulHashable σ]
    {a} {kept : Formula Nat} (ds : Fair) (initial : List Nat)
    (translated : ltl3ba (kept.toNNF false) = some a)
    (indexed : t.Indexed) (roots : ∀ i ∈ initial, i < t.states.size)

include translated indexed roots in
theorem snapshot {r : Result Vertex (St (IdTable σ))} (table : r.state.table = t)
    (first : streettRunP (restore a ds (snap sys t)) 0
      (TGBAProduct.expandWithOptsOfStep a (snap sys t) (restore a ds (snap sys t)))
      (TGBAProduct.initialStates a initial) =
      (match r with | .direct anchor stem _ _ => some (anchor, stem) | _ => none, r.first))
    (known : AuxAll (fun v => t.Expanded sys v.1) r.first)
    (later : ∀ aux mid anchor wit ws opts C n final,
      r = .candidate aux mid anchor wit ws opts C n final →
      pruneLoopP (restore a ds (snap sys t))
        (TGBAProduct.keptExpandWithOptsOfStep a (snap sys t) (restore a ds (snap sys t)))
        (aux.live.size + aux.dead.size) aux.pending.toList =
          some (some (anchor, wit, ws, opts, C), n)) :
    Validated (fun v => v.1 < t.states.size) r.explored
      (r.request (internSys sys) a ds (TGBAProduct.initialStates a initial)) := by
  let steps := fun i => (snap sys t i).1
  let labels := fun i => (snap sys t i).2
  let spec := streettRSpecOf a steps labels ds
  let cs := CompiledSpec.of spec
  have wf := CompiledSpec.of_wf spec
  have coherent := TGBAProduct.expand_coherent a steps labels
  have optsOK := TGBAProduct.expandWithOpts_coherent a steps labels cs
  have bits := TGBAProduct.expandWithOpts_bits a steps labels cs wf (fun _ => rfl)
  let starts := TGBAProduct.initialStates a initial
  have proj := streettRunF_eq cs wf 0 _ _ _ _ coherent optsOK bits starts
  have memo := streettRunF_witOK cs wf 0 _ _ _ _ coherent optsOK bits starts
  rw [streettRunP_eq] at first
  have same : restore a ds (snap sys t) = cs := rfl
  have rows : TGBAProduct.expandWithOptsOfStep a (snap sys t) cs =
      TGBAProduct.expandWithOpts a steps labels cs := rfl
  rw [same, rows] at first
  unfold starts at proj memo
  rw [first] at proj memo
  have compat : spec.Compat _ _ :=
    TGBAProduct.streettRSpecOf_compat a steps labels a.numAcceptSets (hoistedOptions ds)
  have bound : ∀ s v, ∀ m ∈ TGBAProduct.edgeMarks a steps labels s v, m < spec.numMarks :=
    TGBAProduct.edgeMarks_lt a steps labels (ltl3ba_marks_lt _ translated)
  have finite := TGBAProduct.finiteReach a (ltl3ba_wellFormed _ translated) steps labels initial
    (snap_finiteReach sys indexed initial (fun i hi => Nat.le_of_lt (roots i hi)))
  cases r with
  | empty => exact True.intro
  | direct anchor stem aux final =>
    change final.table = t at table
    have snapEq : final.snapshot (internSys sys) = snap sys t :=
      congrArg (snap sys) table
    have accepted := direct _ _ (predecessor sys t a) spec _ compat _ coherent _ bound finite
      (anchor:=anchor) (stem:=stem) (aux:=aux.proj) proj.symm
      (fun s hs => (known.witness s hs).lt) (aux.live.size + aux.dead.size)
    simp only [Result.request, Result.explored, Validated, Request.build, snapEq,
      TGBAProduct.getSuccessorsOfStep_eq']
    rw [memoGraph_eq aux.witness aux.witnessSuccs (TGBAProduct.getSuccessors a steps labels) memo]
    exact accepted
  | candidate aux mid anchor wit ws opts C n final =>
    have step := later aux mid anchor wit ws opts C n final rfl
    have re : TGBAProduct.keptExpandWithOptsOfStep a (snap sys t) cs =
        TGBAProduct.keptExpandWithOpts a steps labels cs := rfl
    rw [pruneLoopP_eq, same, re] at step
    obtain ⟨map, good⟩ := pruneLoopF_eq cs wf cs.spec _ (TGBAProduct.keptExpandWithOpts_coherent a steps labels cs)
      (TGBAProduct.keptExpandWithOpts_bits a steps labels cs wf (fun _ => rfl) (fun _ => rfl))
      (aux.live.size + aux.dead.size) aux.pending.toList
    rw [step] at map
    have cache := good _ step anchor wit ws opts C rfl
    have accepted := candidate _ _ (predecessor sys t a) spec _ compat _ coherent _ bound finite
      (anchor:=anchor) (wit:=wit) (opts:=opts) (C:=C) (aux:=aux.proj) proj.symm
      (fun s hs => (known.dead s hs).lt) (n:=n) map.symm
    change final.table = t at table
    have snapEq : final.snapshot (internSys sys) = snap sys t :=
      congrArg (snap sys) table
    simp only [Result.request, Result.explored, Validated, Request.build, snapEq, same,
      TGBAProduct.getSuccessorsOfStep_eq', memoGraph_eq _ _ _ cache]
    exact accepted

end Witness
end GenericLasso.Interned.Outer
