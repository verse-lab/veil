module

public import PassClosing
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

/-! At the return from a flush, reassemble the common invariant,
including all free storage and the unmodified discovery counter. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Flush Scan Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ}
    {mask : Nat} {bits : List W}

def freed (b : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ) (bits : List W) (mask : Nat) :=
  let n := Parent.atRow b f
  (c.retired b f f.val.pos mask).atMem (c.frame fs.length) ⋆
    (liveAt c.l (c.slot f.val.pos) ((rows b).drop f.val.pos) ⋆
      (packed c.ptr (c.edge n) (buffer b.liveSuccs b.liveOpts f.val.pos) ⋆
        wordsAt (c.label n) (bits.drop n)))

def keptData (b : StreettAuxF σ) (fs : Frames σ) (bits : List W) (selected : W) (R : Region) :=
  stackAt c.l c.d.keys b ⋆ (c.ancestors b fs ⋆ (c.buffers b bits ⋆
    (c.dynamic b.live.size bits.length (b.live.size+b.dead.size) ⋆ (c.fixed selected ⋆ R))))

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

theorem closing_after (h : Invariant c.d c.cs a (f::fs) bits)
    (v : (c.closing a f fs bits mask).Valid c.cs.numMarks)
    (selected : W) (ps : Array (Candidate σ)) (kept R : Region) :
    let b := Recorded.materialize a (f::fs)
    let n := Parent.atRow b f
    let x := c.closing a f fs bits mask
    let T := c.retainedFrame b f fs bits kept R
    c.ancestors b fs = Witness.links c.l (c.frame fs.length - 80) fs ⋆ kept →
    x.pending.after (x.fields c.cs.numMarks ((c.split h mask).data c.cs c.committed c.spec selected T)) =
      (c.freed b f fs bits mask ⋆ c.bounds (fs.length+1) b.live.size bits.length) ⋆
      c.keptData (dropped b f.val.pos ps) fs (bits.take n) selected R := by
  intro b n x T links
  obtain ⟨arrays,len,_⟩ := (c.split h mask).split v
  have stored : x.retained = b := rfl
  have taken : (bits.take n).length = n := len
  have live : b.live = a.live := (Recorded.preserved a _).1
  have dead : b.dead = a.dead := (Recorded.preserved a _).2.2.1
  have index : b.liveIndex = a.liveIndex := (Recorded.preserved a _).2.1
  have size : (dropped b f.val.pos ps).live.size = f.val.pos :=
    liveFlush_size _ _ _ _ (Nat.le_of_lt (by rw [live];exact h.history.pos List.mem_cons_self))
  have count : (dropped b f.val.pos ps).live.size + (dropped b f.val.pos ps).dead.size =
      b.live.size+b.dead.size := by
    simp only [dropped,live,dead,index]
    exact h.history.retire_count ps
  have earlier : c.ancestors (dropped b f.val.pos ps) fs = c.ancestors b fs :=
    c.meta_same _ _ _ (fun g hg => offset_shrink _ _ (Nat.le_of_lt (h.history.earlier g hg)))
  rw [Cut.data,arrays,keptData,earlier,links,count,size,taken]
  simp only [Component.pending,Pending.after,liveAfter,limits,cursorsAt,copyAt,Component.fields,
    Component.property,Cut.kept,Cut.released,Component.slice,stored,same,Cut.count]
  simp only [T,retainedFrame,extra,x,closing,split,freed,retired,SpareFrame.atMem,
    stackAt,dfsSlot,region,Flush.remaining,rows,buffers,dynamic,fixed,dropped,l,slot,cursors,
    n,Parent.atRow,b]
  ac_rfl

theorem release (h : Invariant c.d c.cs a (f::fs) bits)
    (v : (c.closing a f fs bits mask).Valid c.cs.numMarks)
    (selected : W) (ps : Array (Candidate σ)) (kept R : Region) {m : Mem 64} :
    let b := Recorded.materialize a (f::fs)
    let n := Parent.atRow b f
    let x := c.closing a f fs bits mask
    let T := c.retainedFrame b f fs bits kept R
    c.ancestors b fs = Witness.links c.l (c.frame fs.length - 80) fs ⋆ kept →
    x.pending.after (x.fields c.cs.numMarks ((c.split h mask).data c.cs c.committed c.spec selected T)) m →
    c.loop (History.retire a f ps) fs (bits.take n) selected R m := by
  intro b n x T links pre
  rw [c.closing_after h v selected ps kept R links] at pre
  rw [loop,retire_stack _ _ _ h.history.earlier]
  have size : b.live.size = a.live.size := by rw [show b.live = _ from (Recorded.preserved a _).1]
  have bound : f.val.pos < b.live.size := by rw [size]; exact h.history.pos List.mem_cons_self
  have before : fs.length < c.count :=
    Nat.lt_trans (Nat.lt_succ_self _) h.sizes.2.2
  have slots : b.live.size ≤ c.count := by
    have := c.d.room
    have := h.history.budget
    unfold count
    omega
  have end' : bits.length ≤ c.capacity := Nat.le_trans (Nat.le_add_right _ _) h.extent
  obtain ⟨_,len,slice⟩ := (c.split h mask).split v
  have taken : (bits.take n).length = n := len
  have used : n ≤ bits.length := by rw [List.length_take] at taken;omega
  have height : (dropped b f.val.pos ps).live.size = f.val.pos :=
    liveFlush_size _ _ _ _ (Nat.le_of_lt bound)
  have occupancy : memoryAt c (dropped b f.val.pos ps) fs (bits.take n) selected R =
      c.bounds fs.length f.val.pos n ⋆
      c.keptData (dropped b f.val.pos ps) fs (bits.take n) selected R := by
    rw [memoryAt,keptData,taken,height]
    ac_rfl
  rw [occupancy]
  refine sep_mono (c.reclaim_bounds ((rows b).drop f.val.pos) x.slice (bits.drop n)
    (c.retired b f f.val.pos mask) _ _ _ _ _ ?_ ?_ ?_ before slots end') (fun _ z => z) pre
  · have ss : b.liveSuccs.size = b.live.size := v.valid.succs
    have os : b.liveOpts.size = b.live.size := v.valid.opts
    simp [rows,ss,os,Nat.le_of_lt bound]
  · change (bits.drop n).length = x.slice.length at slice
    rw [←slice,List.length_drop]
    omega
  · rw [List.length_drop];omega

end GenericLasso.Interned.Loop.Arena
