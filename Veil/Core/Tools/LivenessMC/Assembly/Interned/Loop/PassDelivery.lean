module

public import PassChild
import all Lasso.InternNat.Check
import all Kraken.Separation

/-! A callback owns the unused edge buffer and the size word of the new
frame. It observes the pushed vertex at the frame's slot pointer. The
rest of the search, including earlier rows, is a separation frame. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Push Scan Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a b : StreettAuxF σ} {fs : Frames σ} {bits : List W}

def ticket (q : σ) (p : W) (height n : Nat) (size : W) : Region :=
  wordAt (p+24) size ⋆ (wordAt (p+48) (c.slot height) ⋆
    (rowAt c.l (c.slot height) q #[] #[] ⋆ (wordAt (c.pass+72) (c.edge n) ⋆
      (wordAt (c.pass+80) (c.label n) ⋆ wordAt (c.pass+88) (c.free n)))))

def request (q : σ) (p : W) (height n : Nat) : Region :=
  c.ticket q p height n 0 ⋆ c.spareRows n

def writeRow (n : Nat) (out : Expansion σ) : Region :=
  packed c.ptr (c.edge n) (pairs out.val.1 out.val.2.2 0) ⋆
    wordsAt (c.label n) (out.val.2.1.toList.map (fun x => BitVec.ofNat 64 (marksToBitmask x)))

def response (q : σ) (p : W) (height n : Nat) (out : Expansion σ) : Region :=
  c.ticket q p height n (.ofNat 64 out.val.1.size) ⋆
    (c.writeRow n out ⋆ c.spareRows (n+out.val.1.size))

def supplied (b : StreettAuxF σ) (n : Nat) (q : σ) (ms : Std.HashSet Nat)
    (out : Expansion σ) (e : W) : Expanded σ L :=
  ⟨c.l,c.d.keys,b,c.cs,c.committed,q,ms,out,c.pass,c.edge n,c.label n,c.free n,e⟩

def waiting (b : StreettAuxF σ) (fs : Frames σ) (bits : List W)
    (old : W) (R : Region) (ms : Std.HashSet Nat) : Region :=
  let p := c.frame b.dstack.size
  wordAt (c.pass+40) (c.frame c.count) ⋆ (wordAt (c.pass+48) (c.slot (b.live.size+1)) ⋆
    (wordAt (c.pass+56) (c.slot c.count) ⋆ (wordAt (c.pass+64) (.ofNat 64 (b.live.size+1)) ⋆
    (wordAt (c.pass+152) (.ofNat 64 (c.prior + (b.live.size+1+b.dead.size))) ⋆
    (wordAt (p+56) (.ofNat 64 (marksToBitmask ms)) ⋆ (wordAt (p+72) (c.free bits.length) ⋆
    (wordAt (c.pass+24) c.dfs ⋆ (wordAt (c.pass+96) (.ofNat 64 (1 <<< c.cs.numMarks)) ⋆
    (c.policy old ⋆ (c.ancestors b fs ⋆ (c.buffers b bits ⋆
    (c.spareFrames (fs.length+1) ⋆ (c.spareSlots (b.live.size+1) ⋆ R)))))))))))))

def preserved (b : StreettAuxF σ) (fs : Frames σ) (bits : List W)
    (old : W) (R : Region) (q : σ) (ms : Std.HashSet Nat) : Region :=
  let v := (streettPushF b q ms).1
  let p := c.frame b.dstack.size
  statusAt c.ptr (status v.liveIndex v.dead) c.d.keys ⋆ (dfsAt c.dfs v.dstack.toList ⋆
    (liveAt c.l c.live (rows b) ⋆ (wordAt (p+16) 0 ⋆ (wordAt (p+64) (.ofNat 64 b.live.size) ⋆
    (wordAt (c.pass+104) (.ofNat 64 (fullAccMask c.cs.numMarks)) ⋆
      (wordAt (p+32) (c.edge bits.length) ⋆ (wordAt (p+40) (c.label bits.length) ⋆
      c.waiting b fs bits old R ms)))))))

def renewed (b : StreettAuxF σ) (fs : Frames σ) (bits : List W)
    (old : W) (R : Region) (ms : Std.HashSet Nat) (out : Expansion σ) : Region :=
  c.spareRows (bits.length+out.val.1.size) ⋆ c.waiting b fs bits old R ms

variable [Inhabited σ]

theorem handoff (h : Invariant c.d c.cs a fs bits) (old : W) (R : Region)
    (q : σ) (ms : Std.HashSet Nat) :
    let b := Recorded.materialize a fs
    c.issued b fs bits old R q ms = c.request q (c.frame b.dstack.size) b.live.size bits.length ⋆
      c.preserved b fs bits old R q ms := by
  intro b
  have size : b.liveSuccs.size = b.live.size := by
    rw [show b.live = _ from (Recorded.preserved a _).1]
    exact h.size
  have opts : b.liveOpts.size = b.live.size := h.aligned.size.trans size
  have append : rows (streettPushF b q ms).1 = rows b ++ [(q,#[],#[])] := by
    simp only [rows, streettPushF, Array.toList_push]
    rw [List.zip_append (by simp [size,opts]), List.zip_append (by simp [size,opts])]
    rfl
  have len : (rows b).length = b.live.size := by simp [rows,size,opts]
  rw [issued,stackAt,append,live_push,len,request,ticket,preserved,waiting,c.slot_next]
  simp only [policy,fieldsAt,fields,Fields.prepare,Fields.finish,
    cells,keep,fixed,bounds,l,sep_emp,slot,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1 from rfl,
    show b.live.size + 1 + b.dead.size = b.live.size + b.dead.size + 1 by omega]
  ac_rfl

theorem sufficient (h : Invariant c.d c.cs a fs bits)
    (q : σ) (ms : Std.HashSet Nat) (out : Expansion σ) (legal : Legal c.d c.cs out.val) (e : W) :
    let x := c.supplied (Recorded.materialize a fs) bits.length q ms out e
    x.Valid ∧ ¬x.capacity < x.size := by
  have le : bits.length + c.d.degree ≤ c.capacity := h.extent
  have fit : c.capacity < 2^60 := c.d.edges
  have size := legal.size
  have live := (Recorded.preserved a fs).1
  refine ⟨⟨?_,?_,legal.size_lt,?_,trivial⟩,?_⟩
  · simp only [supplied,h.size,live]
  · simp only [supplied,h.aligned.size,h.size,live]
  all_goals simp only [supplied,Expanded.size,free,BitVec.lt_def,BitVec.toNat_ofNat];omega

theorem receive (h : Invariant c.d c.cs a fs bits)
    (old : W) (R : Region) (q : σ) (ms : Std.HashSet Nat)
    (out : Expansion σ) (legal : Legal c.d c.cs out.val) {m : Mem 64} :
    let b := Recorded.materialize a fs
    (c.response q (c.frame b.dstack.size) b.live.size bits.length out ⋆
      c.preserved b fs bits old R q ms) m →
    ∃ e, (c.supplied b bits.length q ms out e).before (c.renewed b fs bits old R ms out) m := by
  intro b mem
  rw [response,ticket,sep_assoc,sep_assoc,sep_assoc,sep_assoc] at mem
  rw [sep_comm_l _ (rowAt _ _ _ _ _),sep_comm_l _ (rowAt _ _ _ _ _)] at mem
  obtain ⟨a₁,a₂,j,d,⟨e,_,live⟩,other⟩ := mem
  refine ⟨e,?_⟩
  have main := show (liveSlot (c.slot b.live.size) (c.l.ptr q) e (.ofNat 64 0) ⋆ _) m
    from ⟨a₁,a₂,j,d,live,other⟩
  rw [Expanded.before,ite_eq_right (c.sufficient h q ms out legal e).2]
  refine Eq.mp (congrArg (fun P : Region => P m) ?_) main
  simp only [liveSlot,writeRow,preserved,supplied,Expanded.row,Retain.Row.before,Retain.Row.fields,
    Expanded.held,Expanded.frame,Expanded.slot,Expanded.pushed,Expanded.size,Expanded.data,Expanded.marks,
    renewed,l,frame,slot,sep_emp,show BitVec.ofNat 64 0 = 0 from rfl,b]
  ac_rfl

end GenericLasso.Interned.Loop.Arena
