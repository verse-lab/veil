module

public import PassControl
import all Lasso.InternNat.Check
import all Kraken.Separation

/-! Claim a single frame and live slot from their own unused suffixes.
Root and tree-edge discovery use the very same allocation. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Push Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ}
    {bits : List W}

def fields (b : StreettAuxF σ) (n : Nat) (x : SpareFrame) : Fields :=
  ⟨c.frame c.count,c.slot b.live.size,c.slot c.count,.ofNat 64 b.live.size,
    c.edge n,c.label n,c.free n,.ofNat 64 (c.prior + (b.live.size+b.dead.size)),
    x.cursor,x.size,x.row,x.labels,x.slot,x.incoming,x.pos,x.free⟩

def start (b : StreettAuxF σ) (n : Nat) (x : SpareFrame) (y : SpareLive)
    (roots : List σ := []) (base : W := 0) : Start σ :=
  ⟨c.l,c.d.keys,b,roots,c.pass,base,c.frame b.dstack.size,c.fields b n x,
    ⟨y.state,y.ptr,y.size,x.low,x.mask⟩⟩

def keep (b : StreettAuxF σ) (fs : Frames σ) (bits : List W) (old : W) (R : Region) : Region :=
  c.ancestors b fs ⋆ (c.buffers b bits ⋆
    (c.fixed old ⋆ (c.bounds (fs.length+1) (b.live.size+1) bits.length ⋆ R)))

def lease (b : StreettAuxF σ) (fs : Frames σ) (bits : List W) (old : W) (R : Region)
    (x : SpareFrame) (y : SpareLive) : Region :=
  (c.start b bits.length x y).request (c.keep b fs bits old R)

def issued (b : StreettAuxF σ) (fs : Frames σ) (bits : List W) (old : W) (R : Region)
    (q : σ) (ms : Std.HashSet Nat) : Region :=
  stackAt c.l c.d.keys (streettPushF b q ms).1 ⋆
    (fieldsAt c.pass (c.frame b.dstack.size)
      (((c.fields b bits.length ⟨0,0,0,0,0,0,0,0,0,0⟩).prepare
        (.ofNat 64 (marksToBitmask ms))).finish) ⋆ c.keep b fs bits old R)

variable [Inhabited σ]

theorem room (h : Invariant c.d c.cs a fs bits) (x : SpareFrame) (y : SpareLive)
    (roots : List σ := []) (base : W := 0) :
    (c.start (Recorded.materialize a fs) bits.length x y roots base).room := by
  obtain ⟨live,_,_,ds,_⟩ := Recorded.preserved a fs
  have := c.d.room
  have size := h.history.budget
  have space : a.live.size < c.count := by unfold count; omega
  have depth : a.dstack.size < c.count := by rw [h.history.shape.depth];exact h.sizes.2.2
  simp only [Start.room,start,fields,ds,live]
  exact ⟨c.frame_ne depth (Nat.le_refl _),c.slot_ne space (Nat.le_refl _)⟩

theorem valid (h : Invariant c.d c.cs a fs bits) (x : SpareFrame) (y : SpareLive)
    (roots : List σ) (base : W) (allowed : roots ⊆ c.d.keys)
    (short : roots.length < 2^61) :
    (c.start (Recorded.materialize a fs) bits.length x y roots base).Valid := by
  obtain ⟨live,index,_,_,ss,os⟩ := Recorded.preserved a fs
  refine ⟨c.d.unique,fun _ hq => allowed hq,short,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · intro q j hit
    simp only [start,index] at hit
    have := (h.history.lookup.bwd _ _ hit).1
    have := h.sizes.1
    omega
  · simp only [start,ss,live,h.history.sizes.1]
  · simp only [start,os,live,h.history.sizes.2]
  · simp only [start,live]
    have := h.sizes.2.1
    omega

theorem allocated (h : Invariant c.d c.cs a fs bits) (x : SpareFrame) (y : SpareLive)
    (old : W) (R : Region) (q : σ) (ms : Std.HashSet Nat) :
    let b := Recorded.materialize a fs
    (c.start b bits.length x y).inserted q ms (c.keep b fs bits old R) =
      c.issued b fs bits old R q ms := by
  intro b
  rw [Start.inserted,ite_eq_left (c.room h x y)]
  rfl

theorem claim (h : Invariant c.d c.cs a fs bits) (old : W) (R : Region) {m : Mem 64}
    (mem : c.loop a fs bits old R m) :
    ∃ x y, c.lease (Recorded.materialize a fs) fs bits old R x y m := by
  let b := Recorded.materialize a fs
  have ds : b.dstack.size = fs.length := ((congrArg Array.size
    (Recorded.preserved a fs).2.2.2.1).trans h.history.shape.depth)
  have size : b.live.size = a.live.size := by rw [(show b.live = _ from (Recorded.preserved a fs).1)]
  have fit : fs.length < c.count := h.sizes.2.2
  have left : b.live.size < c.count := by
    have := c.d.room
    have := h.history.budget
    unfold count;omega
  let tail := stackAt c.l c.d.keys b ⋆ (c.ancestors b fs ⋆ (c.buffers b bits ⋆
    (c.dynamic b.live.size bits.length (b.live.size+b.dead.size) ⋆
      (c.fixed old ⋆ (c.spareRows bits.length ⋆ R)))))
  have split : (c.spareFrames fs.length ⋆ (c.spareSlots b.live.size ⋆ tail)) m := by
    change c.memoryAt b fs bits old R m at mem
    unfold memoryAt bounds at mem
    unfold tail
    exact Eq.mp (congrArg (fun P : Region => P m) (by ac_rfl)) mem
  rw [spareFrames,show c.count - fs.length = c.count - (fs.length+1) + 1 by omega] at split
  obtain ⟨x,frm⟩ := reserve_take _ _ _ _ _ _ split
  rw [← c.frame_next,sep_comm_l _ (c.spareSlots _),sep_comm_l _ (c.spareSlots _),
      spareSlots,show c.count - b.live.size = c.count - (b.live.size+1) + 1 by omega] at frm
  obtain ⟨y,slot⟩ := reserve_take _ _ _ _ _ _ frm
  rw [← c.slot_next] at slot
  refine ⟨x,y,?_⟩
  change c.lease b fs bits old R x y m
  rw [lease,Start.request,Start.spareAt,ite_eq_left (c.room h x y)]
  refine Eq.mp (congrArg (fun P : Region => P m) ?_) slot
  simp only [tail, start, fields, ds, fieldsAt, cells, Spare.atSlots, SpareLive.atMem,
    SpareFrame.atMem, keep, bounds, spareFrames, spareSlots, idleFrames, idleLive, dynamic,sep_emp]
  ac_rfl

end GenericLasso.Interned.Loop.Arena
