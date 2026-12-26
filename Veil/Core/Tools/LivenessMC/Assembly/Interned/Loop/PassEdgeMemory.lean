module

public import PassArena
import all Kraken.Separation

@[expose] public section
namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {f g : Frame σ Nat} {fs : Frames σ}
    {low mask : Nat}

theorem dfs_top (depth : Nat) (ds : Array (Nat × Nat)) (len : ds.size = depth+1)
    (top : ds.back? = some (low,mask)) :
    dfsAt c.dfs ds.toList =
      dfsAt c.dfs ds.pop.toList ⋆ dfsSlot (c.frame depth) (.ofNat 64 low) (.ofNat 64 mask) := by
  obtain ⟨prior, eq⟩ := Array.back?_eq_some_iff.mp top
  rw [eq,Array.size_push] at len
  rw [eq,Array.toList_push,dfs_push,Array.pop_push,Array.length_toList,Nat.succ.inj len]
  rfl

def view (depth : Nat) (bits : List W) (childCapacity : W := 0) : Parent σ :=
  ⟨c.frame depth,c.pass,c.edges,c.labels,c.live,childCapacity,c.ptr,c.d.keys,bits⟩

def policy (old : W) : Region :=
  Select.inputAt c.pass c.spec (Select.options c.cs 0) (Select.groups c.cs 0)
    (.ofNat 64 c.committed) old ⋆ (wordAt (c.pass+120) (.ofNat 64 c.cs.numOptions) ⋆
    wordAt (c.pass+144) (.ofNat 64 ((1 <<< c.cs.numOptions) - 1)))

def core (b : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ)
    (ds : Array (Nat × Nat)) (bits : List W) (old : W) (R : Region) : Region :=
  let p := c.frame fs.length
  liveAt c.l c.live (rows b) ⋆ (dfsAt c.dfs ds.toList ⋆
    (c.ancestors b fs ⋆ (wordAt (p+48) (c.slot f.val.pos) ⋆
    (wordAt (p+56) (.ofNat 64 f.val.acc) ⋆ (wordAt (p+72) (c.free (Parent.atRow b f)) ⋆
    (c.dynamic b.live.size bits.length (b.live.size+b.dead.size) ⋆
    (wordAt (c.pass+24) c.dfs ⋆ (c.policy old ⋆
    (c.spareSlots b.live.size ⋆ (c.spareRows bits.length ⋆ R))))))))))

def rest (b : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ)
    (bits : List W) (old : W) (R : Region) : Region :=
  c.spareFrames (fs.length+1) ⋆ c.core b f fs b.dstack.pop bits old R

theorem ready (bits : List W) (old : W) (R : Region)
    (len : b.dstack.size = fs.length+1) (top : b.dstack.back? = some (low,mask)) :
    c.memoryAt b (f::fs) bits old R = (c.view fs.length bits).ready b f c.cs.numMarks
      (.ofNat 64 low) (.ofNat 64 mask) (c.rest b f fs bits old R) := by
  simp only [memoryAt, stackAt, ancestors, buffers, metadata, fixed, bounds,
    Parent.ready, frameAt, Parent.edgeBase, Parent.markBase, Parent.atRow,
    view, rest, core, policy, l, edge, label, List.length_cons]
  rw [c.dfs_top _ _ len top,dfsSlot]
  ac_rfl

theorem rest_replace (b : StreettAuxF σ) (f : Frame σ Nat) (fs : Frames σ)
    (bits : List W) (old : W) (R : Region) (pair : Nat × Nat) :
    c.rest {b with dstack := b.dstack.pop.push pair} (advance f) fs bits old R =
      c.rest b f fs bits old R := by
  simp only [rest,core,Array.pop_push]
  rw [c.meta_same {b with dstack := b.dstack.pop.push pair} b fs (fun _ _ => rfl)]
  rfl

/-- Cursor updates and back edges preserve the entire frame allocation.
Only the three words returned by dispatch and merge change. -/
theorem ready_after (bits : List W) (old : W) (R : Region)
    (len : b.dstack.size = fs.length+1) (l k : W) :
    c.memoryAt {b with dstack := b.dstack.pop.push (l.toNat,k.toNat)} (advance f::fs) bits old R =
      (c.view fs.length bits).ready b (advance f) c.cs.numMarks l k (c.rest b f fs bits old R) := by
  rw [c.ready bits old R (by simp [len]) (Array.back?_push ..),c.rest_replace,
    BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]
  rfl

def retired (b : StreettAuxF σ) (child : Frame σ Nat) (ll mm : Nat) : SpareFrame :=
  let n := Parent.atRow b child
  ⟨.ofNat 64 ll,.ofNat 64 mm,.ofNat 64 child.val.idx,.ofNat 64 child.val.succ.size,
    c.edge n,c.label n,c.slot child.val.pos,.ofNat 64 child.val.acc,.ofNat 64 child.val.pos,c.free n⟩

def parentView (b : StreettAuxF σ) (child : Frame σ Nat) (depth : Nat) (bits : List W) :=
  c.view depth bits (c.free (Parent.atRow b child))

def parentRest (b : StreettAuxF σ) (parent : Frame σ Nat) (fs : Frames σ)
    (bits : List W) (old : W) (R : Region) :=
  c.spareFrames (fs.length+2) ⋆ c.core b parent fs b.dstack.pop.pop bits old R

variable {ll mm : Nat}

theorem parent_ready (bits : List W) (old : W) (R : Region)
    (len : b.dstack.size = fs.length+2) (top : b.dstack.back? = some (ll,mm))
    (previous : b.dstack.pop.back? = some (low,mask)) :
    c.memoryAt b (f::g::fs) bits old R =
      (c.parentView b f fs.length bits).memory b g f c.cs.numMarks ll mm
        (.ofNat 64 low) (.ofNat 64 mask) (c.parentRest b g fs bits old R) := by
  simp only [memoryAt, stackAt, ancestors, buffers, metadata, fixed, bounds,
    Parent.memory, Parent.ready, Parent.childAt, frameAt, Parent.edgeBase, Parent.markBase,
    Parent.atRow, parentView, view, parentRest, core, policy, l, edge, label, slot,
    List.length_cons]
  rw [c.dfs_top _ _ len top, c.dfs_top fs.length b.dstack.pop
    (by rw [Array.size_pop,len]; omega) previous,c.frame_next]
  simp only [dfsSlot]
  ac_rfl

theorem parent_after (bits : List W) (old : W) (R : Region) (l k : W)
    (len : b.dstack.size = fs.length+2) (space : fs.length+2 ≤ c.count)
    (ll mm : Nat) {m : Mem 64} :
    let ds := b.dstack.pop.pop.push (l.toNat,k.toNat)
    let next := {b with dstack := ds}
    let p := c.parentView b f fs.length bits
    (p.ready next g c.cs.numMarks l k
      (p.childAt next f ll mm ⋆ c.parentRest b g fs bits old R)) m →
    c.memoryAt next (g::fs) bits old R m := by
  intro ds next p h
  have room : c.count - (fs.length+1) = c.count - (fs.length+2) + 1 := by omega
  have retire : p.childAt next f ll mm = (c.retired b f ll mm).atMem (c.frame (fs.length+1)) := by
    rw [c.frame_next];rfl
  have tail : c.rest next g fs bits old R =
      c.spareFrames (fs.length+1) ⋆ c.core b g fs b.dstack.pop.pop bits old R := by
    simp only [rest,core,next,ds,Array.pop_push]
    rw [c.meta_same next b fs (fun _ _ => rfl)]
    rfl
  rw [c.ready bits old R (by simp [next,ds,len]) (show next.dstack.back? =
      some (l.toNat,k.toNat) from Array.back?_push ..), BitVec.ofNat_toNat,
      BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq,tail]
  rw [retire,parentRest,←sep_assoc _ (c.spareFrames _)] at h
  unfold Parent.ready at h ⊢
  refine sep_mono (fun _ a => a) (fun _ => sep_mono (fun _ a => a)
    (fun _ => sep_mono ?_ (fun _ a => a))) h
  intro m mem
  rw [spareFrames,room]
  exact reserve_pop _ _ _ _ (c.retired b f ll mm) _ (by rwa [spareFrames,c.frame_next (fs.length+1)] at mem)

end GenericLasso.Interned.Loop.Arena
