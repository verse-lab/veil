module

public import PassDelivery
import all Lasso.InternNat.Check
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Push Scan Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {fs : Frames σ} {bits : List W}

theorem bump_edge (i j : Nat) :
    c.edge (i+j) = c.edge i + (BitVec.ofNat 64 j <<< 4) := by
  rw [edge,edge,endAt,endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc,
      BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem bump_label (i j : Nat) :
    c.label (i+j) = c.label i + (BitVec.ofNat 64 j <<< 3) := by
  rw [label,label,endAt,endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc,
      BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem bump_free (i j : Nat) (fit : i+j ≤ c.capacity) :
    c.free (i+j) = c.free i - BitVec.ofNat 64 j := by
  rw [free,free,← Nat.sub_sub]
  have sub : BitVec.ofNat 64 (c.capacity-i-j) + BitVec.ofNat 64 j = .ofNat 64 (c.capacity-i) := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
  exact (BitVec.add_sub_cancel _ _).symm.trans (congrArg (· - BitVec.ofNat 64 j) sub)

variable [Inhabited σ]

theorem grow (h : Invariant c.d c.cs a fs bits) (q : σ) (ms : Std.HashSet Nat) (out : Expansion σ) :
    let b := Recorded.materialize a fs
    let x := newFrame q a.live.size ms out
    let w := extended b q ms out
    c.buffers w (bits ++ masks x) = c.buffers b bits ⋆ c.writeRow bits.length out ∧
    c.ancestors w (x::fs) = c.metadata fs.length x bits.length ⋆ c.ancestors b fs := by
  intro b x w
  have shape : w.liveSuccs = b.liveSuccs.push out.val.1 := rfl
  have opts : w.liveOpts = b.liveOpts.push out.val.2.2 := rfl
  have size : b.liveOpts.size = b.liveSuccs.size := h.aligned.size
  have len : bits.length = (buffer b.liveSuccs b.liveOpts 0).length := h.aligned.exactSize
  constructor
  · rw [buffers,memory,shape,opts,append_buffer _ _ _ _ size,packed_append,words_append,← len]
    simp only [buffers,memory,writeRow,edge,label,x,newFrame,masks]
    ac_rfl
  · have eq : c.ancestors w fs = c.ancestors b fs := by
      apply c.meta_same
      intro f hf
      rw [shape,opts,offset_push _ _ size (by rw [h.size]; exact Nat.le_of_lt (h.history.pos hf))]
    rw [ancestors,eq,shape,opts,show x.val.pos = b.liveSuccs.size from h.size.symm,
      offset_push _ _ size (Nat.le_refl _),offset_full size,← len]

theorem extend_loop (h : Invariant c.d c.cs a fs bits) (old : W) (R : Region)
    (q : σ) (ms : Std.HashSet Nat) (out : Expansion σ) (legal : Legal c.d c.cs out.val) (e : W) :
    let b := Recorded.materialize a fs
    let x := newFrame q a.live.size ms out
    (c.supplied b bits.length q ms out e).dispatch (c.renewed b fs bits old R ms out) =
      c.loop (streettPushF a q ms).1 (x::fs) (bits ++ masks x) old R := by
  intro b x
  have size : b.live.size = a.live.size := by rw [show b.live = _ from (Recorded.preserved a _).1]
  have depth : b.dstack.size = fs.length :=
    (congrArg Array.size (Recorded.preserved a _).2.2.2.1).trans h.history.shape.depth
  have len : (masks x).length = out.val.1.size := by simp [masks,x,newFrame,out.property]
  have space : bits.length + out.val.1.size ≤ c.capacity :=
    Nat.le_trans (Nat.add_le_add_left legal.size _) h.extent
  obtain ⟨arrays,anc⟩ := c.grow h q ms out
  change c.buffers (extended b q ms out) (bits ++ masks x) = _ at arrays
  change c.ancestors (extended b q ms out) (x::fs) = _ at anc
  have stored : Recorded.materialize (streettPushF a q ms).1 (x::fs) = extended b q ms out :=
    h.push_stack q ms out
  have lenLive : (extended b q ms out).live.size = b.live.size+1 := Array.size_push q
  rw [loop,stored,memoryAt,arrays,anc,dynamic,lenLive,List.length_append,len,c.bump_edge,c.bump_label,
    c.bump_free _ _ space]
  have ptr : (c.supplied b bits.length q ms out e).frame = c.frame fs.length := by
    change c.frame b.dstack.size = _
    rw [depth]
  have link : (c.supplied b bits.length q ms out e).slot = c.slot a.live.size := by
    change c.slot b.live.size = _
    rw [size]
  have retained : (c.supplied b bits.length q ms out e).retained = extended b q ms out := rfl
  rw [Expanded.dispatch,retained,Expanded.current,ptr,link]
  simp only [renewed,waiting,policy,Expanded.heads,Expanded.data,Expanded.marks,
    Expanded.size,supplied,l,writeRow,depth,x,newFrame,metadata,fixed,bounds,List.length_cons,
    show (extended b q ms out).dead = b.dead from rfl, size,show BitVec.ofNat 64 0 = 0 from rfl]
  ac_rfl

end GenericLasso.Interned.Loop.Arena
