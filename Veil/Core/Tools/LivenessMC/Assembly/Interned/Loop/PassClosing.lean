module

public import PassReclaim
public import PassControl
public import Cut
public import Stem
import all Kraken.Separation

/-! The lowlink root exposes the component, a cut of the shared buffers
and the actual witness links. The remaining fields in its ancestors
stay untouched during scanning, selection and removal. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Flush Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ}
    {mask : Nat} {bits : List W}

theorem links (b : StreettAuxF σ) (fs : Frames σ) :
    ∃ extra, c.ancestors b fs = Witness.links c.l (c.frame fs.length - 80) fs ⋆ extra := by
  induction fs with
  | nil => exact ⟨emp,(emp_sep _).symm⟩
  | cons g gs ih =>
    obtain ⟨other,eq⟩ := ih
    rw [ancestors,eq,List.length_cons,c.frame_next,BitVec.add_sub_cancel,Witness.links,metadata]
    simp only [sep_assoc,slot,show c.l.live = c.live by rfl]
    repeat rw [sep_comm_l _ (wordAt (c.frame _ + 48) _)]
    repeat rw [sep_comm_l _ (Witness.links _ _ _)]
    rw [sep_comm_l (Witness.links _ _ _)]
    exact ⟨_,rfl⟩

def closing (a : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ) (bits : List W) (mask : Nat) :
    Component σ :=
  ⟨c.l,c.d.keys,Recorded.materialize a fs,f.val,f.property,c.pass,c.frame fs.length,
    c.cursors bits.length,c.cursors (Parent.atRow (Recorded.materialize a (f::fs)) f),mask⟩

theorem same (a : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ) (bits : List W) (mask : Nat) :
    (c.closing a f fs bits mask).retained = Recorded.materialize a (f::fs) := rfl

def extra (b : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ) (bits : List W)
    (kept R : Region) : Region :=
  let p := c.frame fs.length
  wordAt (c.pass+40) (c.frame c.count) ⋆ (wordAt (c.pass+56) (c.slot c.count) ⋆
    (wordAt (c.pass+96) (.ofNat 64 (1 <<< c.cs.numMarks)) ⋆
    (wordAt (c.pass+152) (.ofNat 64 (c.prior + (b.live.size+b.dead.size))) ⋆
    (wordAt (p+56) (.ofNat 64 f.val.acc) ⋆ (dfsAt c.dfs b.dstack.pop.toList ⋆
    (kept ⋆ (c.bounds (fs.length+1) b.live.size bits.length ⋆ R)))))))

def retainedFrame (b : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ) (bits : List W)
    (kept R : Region) :=
  Witness.links c.l (c.frame fs.length - 80) fs ⋆ c.extra b f fs bits kept R

variable [Inhabited σ]

def split (h : Invariant c.d c.cs a (f::fs) bits) (mask : Nat) :
    Cut (c.closing a f fs bits mask) :=
  ⟨c.edges,c.labels,bits,h.aligned.exactSize,rfl,rfl,rfl,rfl⟩

theorem closing_valid (h : Invariant c.d c.cs a (f::fs) bits)
    (done : f.val.idx = f.val.succ.size) (top : a.dstack.back? = some (f.val.pos,mask))
    (fit : mask < 2^64) :
    (c.closing a f fs bits mask).Valid c.cs.numMarks := by
  obtain ⟨_,_,_,_,_,legal,_⟩ := h.back
  have pos := h.history.pos List.mem_cons_self
  obtain ⟨live,_,_,_,_,_⟩ := Recorded.preserved a (f::fs)
  refine ⟨done,?_,c.marks,fit,legal.size_lt,?_,?_⟩
  · rw [closing]
    simp only [(Recorded.preserved a fs).2.2.2.1,top]
  · simp only [closing,(Recorded.preserved a fs).1,pos]
  refine ⟨c.d.unique,?_,?_,?_,?_,?_⟩
  all_goals simp only [Component.pending,same,live]
  · exact h.history.cover
  · exact Nat.le_of_lt pos
  · exact h.sizes.2.1
  · exact h.size
  · exact h.aligned.size.trans h.size

theorem closing_before (h : Invariant c.d c.cs a (f::fs) bits)
    (top : a.dstack.back? = some (f.val.pos,mask)) (old : W) (kept R : Region) :
    let b := Recorded.materialize a (f::fs)
    let x := c.closing a f fs bits mask
    c.ancestors b fs = Witness.links c.l (c.frame fs.length - 80) fs ⋆ kept →
    c.loop a (f::fs) bits old R =
      x.before c.cs.numMarks ((c.split h mask).data c.cs c.committed c.spec old
        (c.retainedFrame b f fs bits kept R)) := by
  intro b x links
  have ds : b.dstack = a.dstack := (Recorded.preserved a _).2.2.2.1
  have depth : b.dstack.size = fs.length+1 := by rw [ds];exact h.history.shape.depth
  have top' : b.dstack.back? = some (f.val.pos,mask) := by rw [ds];exact top
  have stored : x.retained = b := rfl
  change c.memoryAt b (f::fs) bits old R = _
  rw [memoryAt,ancestors,links,stackAt,show c.l.dfs = c.dfs from rfl,c.dfs_top _ _ depth top']
  simp only [Component.before,Component.pending,Pending.before,liveBefore,region,limits,cursorsAt,
    copyAt,Component.fields,Cut.data,Component.property,retainedFrame,extra,stored]
  simp only [x,closing,split,metadata,dynamic,fixed,buffers,dfsSlot,l,slot,cursors,Parent.atRow,
    List.length_cons,b]
  ac_rfl

end GenericLasso.Interned.Loop.Arena
