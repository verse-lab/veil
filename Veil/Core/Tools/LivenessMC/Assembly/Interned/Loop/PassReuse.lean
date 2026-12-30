module

public import PassRoots
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

/-! EMPTY returns every frame, live slot, edge, label and status. A
subsequent pass can reuse them with a different restriction and a new
root list, retaining the discoveries already counted by the driver. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Push Scan Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a : StreettAuxF σ} {bits : List W} {roots : List σ} {base : W}
    {x : SpareFrame} {y : SpareLive}

/-- All auxiliary storage shared by the first pass and the rechecks.
A restart changes neither the stack bounds nor the compiled masks. -/
def pool (old : W) : Region :=
  let opts := Select.options c.cs 0
  let gs := Select.groups c.cs 0
  c.bounds 0 0 0 ⋆ (wordAt (c.pass+24) c.dfs ⋆
    (wordAt (c.pass+40) (c.frame c.count) ⋆ (wordAt (c.pass+48) (c.slot 0) ⋆
    (wordAt (c.pass+56) (c.slot c.count) ⋆ (wordAt (c.pass+64) 0 ⋆
    (wordAt (c.pass+72) (c.edge 0) ⋆ (wordAt (c.pass+80) (c.label 0) ⋆
    (wordAt (c.pass+88) (c.free 0) ⋆ (wordAt (c.pass+96) (.ofNat 64 (1 <<< c.cs.numMarks)) ⋆
    (wordAt (c.pass+104) (.ofNat 64 (fullAccMask c.cs.numMarks)) ⋆
    (wordAt (c.pass+112) c.spec ⋆ (wordAt (c.pass+120) (.ofNat 64 c.cs.numOptions) ⋆
    (wordAt (c.pass+128) (.ofNat 64 gs.length) ⋆
    (wordAt (c.pass+144) (.ofNat 64 ((1 <<< c.cs.numOptions) - 1)) ⋆
    (wordAt (c.pass+160) old ⋆ Select.packedAt c.spec opts gs)))))))))))))))

def idle (current stop old : W) (total : Nat) (status : σ → W) :=
  wordAt (c.pass+8) current ⋆ (wordAt (c.pass+16) stop ⋆
    (wordAt (c.pass+136) (.ofNat 64 c.committed) ⋆
    (statusAt c.ptr status c.d.keys ⋆ (wordAt (c.pass+152) (.ofNat 64 total) ⋆ c.pool old))))

def exhausted (a : StreettAuxF σ) (current stop old : W) :=
  c.idle current stop old (c.prior+(a.live.size+a.dead.size)) (status a.liveIndex a.dead)

def rootArray (base : W) (roots : List σ) := wordsAt base (roots.map c.ptr)

variable [Inhabited σ]

theorem blank (h : Invariant c.d c.cs a [] bits) :
    bits = [] ∧ a.live = #[] ∧ a.dstack = #[] ∧ a.liveSuccs = #[] := by
  have zero := h.history.empty rfl
  have size := h.history.sizes.1.trans zero
  have length := h.aligned.allocation
  rw [h.size,zero,Nat.zero_mul] at length
  refine ⟨List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero length),
    Array.eq_empty_of_size_eq_zero zero, Array.eq_empty_of_size_eq_zero h.history.shape.depth,
    Array.eq_empty_of_size_eq_zero size⟩

theorem idle_eq (h : Invariant c.d c.cs a [] bits)
    (current stop old : W) (R : Region) :
    c.loop a [] bits old (Roots.cursor c.pass current stop R) =
      c.exhausted a current stop old ⋆ R := by
  obtain ⟨rfl,live,ds,ss⟩ := c.blank h
  simp only [loop,memoryAt,Recorded.materialize,stackAt,ancestors,
    rows,live,ds,ss,buffers,memory,show buffer (#[] : Array (Array σ)) a.liveOpts 0 = []
      by simp [buffer],List.length_nil,Array.toList_empty,Array.size_empty,List.zip_nil_left,
    liveAt,dfsAt,packed,wordsAt,emp_sep,exhausted,idle,dynamic,fixed,pool,Select.inputAt,
    Roots.cursor,l,show BitVec.ofNat 64 0 = 0 from rfl]
  ac_rfl

theorem release_claim (h : Invariant c.d c.cs a [] bits) (old : W) (R : Region)
    {m : Mem 64} (input : c.lease a [] bits old R x y m) :
    c.loop a [] bits old R m := by
  have room : (c.start a bits.length x y).room := c.room h x y
  let used := x.atMem (c.frame 0) ⋆ c.spareFrames 1
  let live := y.atMem (c.slot a.live.size) ⋆ c.spareSlots (a.live.size+1)
  let rest := stackAt c.l c.d.keys a ⋆ (c.ancestors a [] ⋆ (c.buffers a bits ⋆
    (c.dynamic a.live.size bits.length (a.live.size+a.dead.size) ⋆
      (c.fixed old ⋆ (c.spareRows bits.length ⋆ R)))))
  have split : (used ⋆ (live ⋆ rest)) m := by
    rw [lease,Start.request,Start.spareAt,ite_eq_left room] at input
    refine Eq.mp (congrArg (fun P : Region => P m) ?_) input
    simp only [used,live,rest,start,fields,fieldsAt,cells,Spare.atSlots,SpareLive.atMem,
      SpareFrame.atMem,keep,bounds,dynamic,sep_emp,h.history.shape.depth,List.length_nil,
      Nat.zero_add]
    ac_rfl
  have frame : ∀ m, used m → c.spareFrames 0 m := by
    intro m mem
    unfold used spareFrames at mem
    rw [c.frame_next] at mem
    rw [spareFrames,show c.count-0 = c.count-1+1 by unfold count; omega]
    exact reserve_pop _ _ _ _ x _ mem
  have slot : ∀ m, live m → c.spareSlots a.live.size m := by
    intro m mem
    unfold live spareSlots at mem
    rw [c.slot_next] at mem
    rw [spareSlots,show c.count-a.live.size = c.count-(a.live.size+1)+1 by
      have := h.history.empty rfl;unfold count;omega]
    exact reserve_pop _ _ _ _ y _ mem
  have done : (c.spareFrames 0 ⋆ (c.spareSlots a.live.size ⋆ rest)) m :=
    sep_mono frame (fun _ => sep_mono slot (fun _ z => z)) split
  refine Eq.mp (congrArg (fun P : Region => P m) ?_) done
  simp only [rest,loop,memoryAt,Recorded.materialize,bounds,List.length_nil]
  ac_rfl

theorem return_empty (h : Invariant c.d c.cs a [] bits)
    (old : W) (R : Region) :
    let b := c.start a bits.length x y roots base
    b.selected = none →
    ∀ m, b.after (c.keep a [] bits old R) m →
      (c.exhausted a b.advanced b.stop old ⋆ (c.rootArray base roots ⋆ R)) m := by
  intro b none' m input
  rw [←c.idle_eq h]
  apply c.release_claim (x := x) (y := y) h
  rw [Start.after,none'] at input
  refine Eq.mp (congrArg (fun P : Region => P m) ?_) input
  simp only [lease,Start.payload,Start.request,Start.arrayAt,rootArray,b,start,keep,
    Roots.cursor,l]
  ac_rfl

theorem rootArray_split (h : Invariant c.d c.cs a [] bits)
    (allowed : roots ⊆ c.d.keys) (short : roots.length < 2 ^ 61) :
    let b := c.start a bits.length x y roots base
    c.rootArray base roots = b.past ⋆ c.rootArray b.advanced b.rest :=
  ((c.start a bits.length x y roots base).split_roots (c.valid h x y roots base allowed short)).1

theorem initial (base old : W) (roots : List σ) (R : Region) :
    c.loop streettInitAuxF [] [] old (c.unread base roots ⋆ R) =
      c.idle base (endAt base roots.length 8) old c.prior (fun _ => 0) ⋆
        (c.rootArray base roots ⋆ R) := by
  have eq : c.unread base roots ⋆ R = Roots.cursor c.pass base (endAt base roots.length 8)
      (c.rootArray base roots ⋆ R) := by simp only [unread,rootArray,Roots.cursor,sep_assoc]
  rw [eq,c.idle_eq (Invariant.init c.d c.cs)]
  have zero : status (streettInitAuxF (State := σ)).liveIndex streettInitAuxF.dead = fun _ => 0 := by
    funext q; simp [streettInitAuxF,status]
  rw [exhausted,zero]
  simp [streettInitAuxF]

end GenericLasso.Interned.Loop.Arena
