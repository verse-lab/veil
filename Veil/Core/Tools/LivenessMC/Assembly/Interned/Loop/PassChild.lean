module

public import PassLease
public import PassEdgeMemory
import all Lasso.InternNat.Check
import all Kraken.Separation

@[expose] public section
namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Push Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ}
    {bits : List W}

def child (b : StreettAuxF σ) (n : Nat) (x : SpareFrame) (y : SpareLive)
    (low mask : Nat) (ix : f.val.idx < f.val.succ.size) : Child σ L :=
  ⟨c.start b n x y,c.cs,c.committed,f,ix,low,mask,c.edge (Parent.atRow b f),
    c.label (Parent.atRow b f)⟩

def atIndex (f : Frame σ Nat) (i : Nat) : Frame σ Nat := ⟨{f.val with idx := i},f.property⟩

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

theorem child_parts (h : Invariant c.d c.cs a (f::fs) bits) (old : W) (R : Region)
    (x : SpareFrame) (y : SpareLive) (low mask : Nat) (ix : f.val.idx < f.val.succ.size) :
    let b := Recorded.materialize a (f::fs)
    let target := c.child b bits.length x y low mask ix
    ∃ tail, ∀ idx : Nat,
      c.keep b (atIndex f idx::fs) bits old R = target.parentAt (.ofNat 64 idx) ⋆ tail := by
  intro b target
  have ds : b.dstack.size = fs.length+1 := ((congrArg Array.size
    (Recorded.preserved a _).2.2.2.1).trans h.history.shape.depth)
  obtain ⟨pos,row,_,marks⟩ := h.aligned.rows f List.mem_cons_self
  obtain ⟨data,eq⟩ := Slices.selected c.ptr c.edges c.labels bits f h.aligned.size pos
    h.aligned.exactSize row marks ix
  change c.buffers b bits = _ at eq
  let p := c.frame fs.length
  refine ⟨data ⋆ (c.ancestors b fs ⋆ (wordAt (p+48) (c.slot f.val.pos) ⋆
    (wordAt (p+56) (.ofNat 64 f.val.acc) ⋆ (wordAt (p+72) (c.free (Parent.atRow b f)) ⋆
      (wordAt (c.pass+24) c.dfs ⋆ (wordAt (c.pass+96) (.ofNat 64 (1 <<< c.cs.numMarks)) ⋆
      (c.policy old ⋆ (c.bounds (fs.length+2) (b.live.size+1) bits.length ⋆ R)))))))),?_⟩
  intro idx
  have addr : target.addr = p := by simp [target,Child.addr,child,start,l,p,frame,ds]
  have pc : p + 16 + 8 = p + 24 := by rw [BitVec.add_assoc];rfl
  rw [keep,ancestors,eq,Child.parentAt,addr,pc]
  simp only [p,metadata,fixed,policy,atIndex,target,child,Child.input,Child.bits,Child.marks,
    Child.target, Dispatch.input,start,l,edge,label,Parent.atRow,List.length_cons,b]
  ac_rfl

theorem child_step (h : Invariant c.d c.cs a (f::fs) bits) (old : W) (R : Region)
    (x : SpareFrame) (y : SpareLive) {low mask : Nat} (top : a.dstack.back? = some (low,mask))
    (hl : low < 2^63) (hm : mask < 2^64) (ix : f.val.idx < f.val.succ.size)
    (fresh : liveStatusOfP a.liveIndex a.dead f.val.succ[f.val.idx] = .unknown) :
    let b := Recorded.materialize a (f::fs)
    let target := c.child b bits.length x y low mask ix
    target.Valid ∧ target.addr = c.frame fs.length ∧ target.result = 1 ∧
    ∃ tail, c.lease b (f::fs) bits old R x y = target.before tail ∧
      target.after tail = c.issued b (advance f::fs) bits old R target.target target.marks := by
  intro b target
  obtain ⟨_,index,dead,ds,_⟩ := Recorded.preserved a (f::fs)
  have depth : b.dstack.size = fs.length+1 := (congrArg Array.size ds).trans h.history.shape.depth
  obtain ⟨_,_,_,_,_,legal,_⟩ := h.back
  have size := legal.size_lt
  change f.val.succ.size < 2^60 at size
  have pos := h.ranges.1
  refine ⟨⟨c.valid h x y [] 0 (by simp) (by simp),legal.closed _ (Array.getElem_mem ix),
    ?_,?_,size,Nat.lt_trans hl (by decide),Nat.lt_trans pos (by decide),hm,c.marks,
    legal.marks _ (Array.getElem_mem _)⟩,?_,?_,?_⟩
  · change liveStatusOfP b.liveIndex b.dead _ = .unknown
    rwa [index,dead]
  · change b.dstack.back? = _
    rwa [ds]
  · simp [target,Child.addr,child,start,l,frame,depth]
  · rw [Child.result,ite_eq_left (show target.arena.room from c.room h x y)]
  obtain ⟨tail,parts⟩ := c.child_parts h old R x y low mask ix
  have next : target.input.next = .ofNat 64 (f.val.idx+1) := by
    have ne : BitVec.ofNat 64 f.val.idx ≠ BitVec.ofNat 64 f.val.succ.size := by
      simp only [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat]
      omega
    rw [Dispatch.Input.next,ite_eq_right (show target.input.idx ≠ target.input.size from ne),BitVec.ofNat_add]
    rfl
  refine ⟨tail,?_,?_⟩
  · rw [lease,show c.keep b (f::fs) bits old R = _ from parts f.val.idx]
    rfl
  · rw [Child.after,next,← parts]
    exact c.allocated (h.bump ix) x y old R target.target target.marks

end GenericLasso.Interned.Loop.Arena
