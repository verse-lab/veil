module

public import PassRelease
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Lasso.SCC.StreettPrune

/-! Connect the selected options to the exact pending array and the
reference continuation. Eliminating a component can also discard it
without touching the pending array. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Flush

set_option maxHeartbeats 6000000

variable {σ : Type u} {L : Type w} {μ : Type x} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ}
    {mask : Nat} {bits : List W}

theorem pending_materialize (a : StreettAuxF σ) (fs : Frames σ) :
    (Recorded.materialize a fs).pending = a.pending := by
  induction fs with
  | nil => rfl
  | cons g gs ih => exact ih

variable [Inhabited σ]

theorem discard_pop (top : a.dstack.back? = some (f.val.pos,mask))
    (missing : mask ≠ fullAccMask c.cs.numMarks) :
    streettPopF c.cs c.committed a f.val = (History.retire a f a.pending,false) := by
  simp only [streettPopF,top,ite_true,bne_iff_ne]
  rw [ite_eq_left missing]
  rfl

theorem retire_pop (top : a.dstack.back? = some (f.val.pos,mask))
    (ps : Array (Candidate σ)) (noHit : (streettPopF c.cs c.committed a f.val).2 = false)
    (pending : (streettPopF c.cs c.committed a f.val).1.pending = ps) :
    streettPopF c.cs c.committed a f.val = (History.retire a f ps,false) := by
  subst ps
  simp only [streettPopF,top,ite_true] at noHit ⊢
  split
  · rfl
  next miss =>
    rw [ite_eq_right miss] at noHit
    split
    · next eq => rw [eq] at noHit;contradiction
    · rfl

theorem quiet (a : StreettAuxF σ) (f : Frame σ Nat) (status : W) (failed : status ≠ 0) :
    (Close.resume c.committed a f.val 0 status).1.pending = a.pending := by
  simp only [Close.resume,ite_eq_right failed,show Select.decode 0 = #[] by decide]
  rfl

variable [LawfulBEq σ] [LawfulHashable σ]

omit [Inhabited σ] in
theorem nonempty (x : Component σ) {n : Nat} (v : x.Valid n) :
    (sccSetOf x.a.live x.step.pos).isEmpty = false := by
  have item : x.a.live[x.step.pos]'v.pos ∈ sccSetOf x.a.live x.step.pos := by
    rw [sccSetOf,mem_sccSet]
    rw [List.drop_eq_getElem_cons (by simpa using v.pos)]
    simp
  exact Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,item⟩

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem live_nodup (h : Invariant c.d c.cs a (f::fs) bits) :
    let x := c.closing a f fs bits mask
    (x.a.live.extract x.step.pos x.a.live.size).toList.Nodup := by
  have full : a.live.toList.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    rw [Array.getElem_toList,Array.getElem_toList] at eq
    exact h.history.lookup.inj _ _ eq
  simp only [Arena.closing,(Recorded.preserved a fs).1,Array.toList_extract]
  exact full.drop.take

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem select_pop (top : a.dstack.back? = some (f.val.pos,mask))
    {selected status : W} (failed : status ≠ 0)
    (result : Close.resume c.committed (Recorded.materialize a fs) f.val selected status =
      (let r := streettPopF c.cs c.committed a f.val
       (Recorded.materialize r.1 fs,r.2))) :
    streettPopF c.cs c.committed a f.val =
      (History.retire a f (Close.resume c.committed (Recorded.materialize a fs)
        f.val selected status).1.pending,false) := by
  refine retire_pop c top _ ?_ ?_
  · have eq := congrArg Prod.snd result
    simpa only [Close.resume,ite_eq_right failed] using eq.symm
  · simpa only [pending_materialize] using
      (congrArg (fun r => r.1.pending) result).symm

theorem found_pop (h : Invariant c.d c.cs a (f::fs) bits)
    (top : a.dstack.back? = some (f.val.pos,mask))
    {selected : W}
    (result : Close.resume c.committed (Recorded.materialize a fs) f.val selected 0 =
      (let r := streettPopF c.cs c.committed a f.val
       (Recorded.materialize r.1 fs,r.2))) :
    let r := streettPopF c.cs c.committed a f.val
    r.2 = true ∧ r.1.pending = a.pending ∧
      r.1.live.size + r.1.dead.size = a.live.size+a.dead.size := by
  have eq := congrArg Prod.snd result
  have hit : (streettPopF c.cs c.committed a f.val).2 = true := by
    simpa only [Close.resume,ite_true] using eq.symm
  refine ⟨hit,?_⟩
  simp only [streettPopF,top,ite_true] at hit ⊢
  split
  · next miss => rw [ite_eq_left miss] at hit; contradiction
  next miss =>
    rw [ite_eq_right miss] at hit
    split
    · exact ⟨rfl,h.history.retire_count a.pending⟩
    next eq => rw [eq] at hit; contradiction

namespace Arena

variable (expand : μ → σ → Expansion σ × μ) (roots : List σ) (m : μ)

theorem drop_run (done : f.val.idx = f.val.succ.size) (ps : Array (Candidate σ))
    (pop : streettPopF c.cs c.committed a f.val = (History.retire a f ps,false)) :
    c.run expand roots m a (f::fs) = c.run expand roots m (History.retire a f ps) fs := by
  apply c.step
  rw [tree,dfsGoM.eq_def]
  have exhausted := Nat.not_lt_of_ge (Nat.le_of_eq done.symm)
  simp only [dite_eq_right exhausted,streettOpsP,pop]

theorem found_run (done : f.val.idx = f.val.succ.size)
    (hit : (streettPopF c.cs c.committed a f.val).2 = true) :
    c.run expand roots m a (f::fs) = some
      (some (f.val.state, (f.val.state :: fs.map (·.val.state)).reverse),
        (streettPopF c.cs c.committed a f.val).1,m) := by
  rw [run,tree,dfsGoM.eq_def]
  have exhausted := Nat.not_lt_of_ge (Nat.le_of_eq done.symm)
  simp only [dite_eq_right exhausted,streettOpsP,hit,List.map_cons]

end Arena
end GenericLasso.Interned.Loop
