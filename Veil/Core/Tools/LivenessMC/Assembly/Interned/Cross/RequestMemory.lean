module

public import PushMemory
public import CallerMemory
import all CallerMemory
import all Lasso.SCC.DijkstraSCC
import all Kraken.Separation

/-! The crossing keeps Dijkstra's open roots in a separate stack.
An expansion yields only the fresh vertex, size field and writable row
suffix. All other words of all three stacks are private to the search. -/
@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Stack Loop Push Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Request

def rootsAt (p pos endPos : W) (x : SpareLive) (cursor : W) :=
  cells [(p+112,cursor),(p+120,endPos),(pos,x.state),(pos+8,x.ptr),(pos+16,x.size)]

theorem prepare {p f pos endPos : W} {t : Fields} {x : SpareLive} {m : Mem 64} {R : Region}
    (bits : W) (h : (fieldsAt p f t ⋆ (rootsAt p pos endPos x pos ⋆ R)) m) :
    let m₁ := write m (f+56) bits
    let m₂ := write m₁ (f+48) t.next
    let m₃ := write m₂ (pos+16) bits
    let m₄ := write m₃ pos t.liveSize
    let m₅ := write m₄ (pos+8) 0
    let m₆ := write m₅ (p+112) (pos+24)
    let m₇ := write m₆ (f+64) t.liveSize
    Cell (p+40) t.framesEnd m ∧ Cell (p+48) t.next m ∧ Cell (p+56) t.liveEnd m ∧
    Cell (p+112) pos m ∧ Cell (p+120) endPos m ∧
    Cell (f+56) t.incoming m ∧ Cell (f+48) t.slot m₁ ∧ Cell (pos+16) x.size m₂ ∧
    Cell (p+64) t.liveSize m₃ ∧ Cell pos x.state m₃ ∧
    Cell (pos+8) x.ptr m₄ ∧ Cell (p+112) pos m₅ ∧ Cell (f+64) t.pos m₆ ∧
    (fieldsAt p f (t.prepare bits) ⋆
       (rootsAt p pos endPos ⟨t.liveSize,0,bits⟩ (pos+24) ⋆ R)) m₇ := by
  unfold fieldsAt rootsAt at h
  have a := (Push.field 13 h).2 bits
  have b := (Push.field 12 a).2 t.next
  have front := h
  rw [sep_comm_l] at front b
  have d := (Push.field 4 b).2 bits
  have e := (Push.field 2 d).2 t.liveSize
  have g := (Push.field 3 e).2 0
  have i := (Push.field 0 g).2 (pos+24)
  refine ⟨(Push.field 0 h).1,(Push.field 1 h).1,(Push.field 2 h).1,
    (Push.field 0 front).1,(Push.field 1 front).1,(Push.field 13 h).1,
    (Push.field 12 a).1,(Push.field 4 b).1,?_,(Push.field 2 d).1,(Push.field 3 e).1,
    (Push.field 0 g).1,?_,?_⟩
  · rw [sep_comm_l] at d
    exact (Push.field 3 d).1
  · rw [sep_comm_l] at i
    exact (Push.field 14 i).1
  · rw [sep_comm_l] at i
    exact (Push.field 14 i).2 t.liveSize

end Request

namespace Search
open Request
variable {σ : Type u} [BEq σ] [Hashable σ] (c : Search σ)

def plan (a : DijkstraAux σ) (fs : List (Step σ)) (f : SpareFrame) : Fields :=
  ⟨c.frame c.count,c.slot a.live.size,c.slot c.count,.ofNat 64 a.live.size,
   c.edge (used fs),c.label (used fs),c.free (used fs),.ofNat 64 (a.live.size+a.dead.size),
   f.cursor,f.size,f.row,f.labels,f.slot,f.incoming,f.pos,f.free⟩

def waiting (n : Nat) (a : DijkstraAux σ) (fs : List (Step σ)) (R : Region) :=
  wordAt (c.pass+24) c.dfs ⋆ (wordAt (c.pass+96) c.spec ⋆
  (wordAt (c.pass+104) (.ofNat 64 ((1 <<< n)-1)) ⋆
  (c.active a.live.toList.reverse ⋆ (c.spareSlots (a.live.size+1) ⋆
  (RootStack.used c.spec a.roots.toList.reverse ⋆
  (idleLive (RootStack.top c.spec a.roots.size + 24) (c.count - (a.roots.size+1)) ⋆
  (c.stack fs ⋆ (c.spareFrames (fs.length+1) ⋆ (c.spareRows (used fs) ⋆ R)))))))))

def preserved (n : Nat) (a : DijkstraAux σ) (fs : List (Step σ)) (q : σ)
    (ms : Std.HashSet Nat) (R : Region) :=
  let b := (dijkstraPush a q ms).1
  let f := c.frame fs.length
  c.fixed n ⋆ (c.dynamic b ⋆ (c.states b ⋆ (c.active a.live.toList.reverse ⋆
    (c.spareSlots (a.live.size+1) ⋆ (RootStack.heap c.spec b.roots.toList.reverse c.count ⋆
    (dfsSlot f (.ofNat 64 a.live.size) 0 ⋆ (wordAt (f+16) 0 ⋆
    (wordAt (f+32) (c.edge (used fs)) ⋆ (wordAt (f+40) (c.label (used fs)) ⋆
    (wordAt (f+56) (.ofNat 64 (marksToBitmask ms)) ⋆
    (wordAt (f+64) (.ofNat 64 a.live.size) ⋆ (wordAt (f+72) (c.free (used fs)) ⋆
    (c.stack fs ⋆ (c.spareFrames (fs.length+1) ⋆ R))))))))))))))

variable {c} {a : DijkstraAux σ} {fs : List (Step σ)} {n : Nat} {m : Mem 64} {R : Region}

variable [Inhabited σ] in
theorem reserve_request (inv : Invariant c a fs) (mem : c.loop n a fs R m) :
    ∃ (f : SpareFrame) (v : Spare) (x : SpareLive),
      (fieldsAt c.pass (c.frame fs.length) (c.plan a fs f) ⋆
       (rootsAt c.pass (RootStack.top c.spec a.roots.size) (RootStack.top c.spec c.count)
          x (RootStack.top c.spec a.roots.size) ⋆
       (c.states a ⋆ (v.atSlots (c.slot a.live.size) (c.frame fs.length) ⋆
        c.waiting n a fs R)))) m := by
  have room : a.roots.size < c.count := Nat.lt_of_le_of_lt inv.roots_size inv.height
  rw [loop] at mem
  repeat rw [sep_comm_l _ (c.spareFrames _)] at mem
  repeat rw [sep_comm_l _ (c.component _)] at mem
  obtain ⟨l,f,h⟩ := Search.push inv mem
  repeat rw [sep_comm_l _ (RootStack.heap _ _ _)] at h
  rw [RootStack.heap,List.length_reverse,Array.length_toList,
    show c.count - a.roots.size = c.count - (a.roots.size+1) + 1 by omega,sep_assoc,sep_comm_l] at h
  obtain ⟨x,h⟩ := reserve_take _ _ _ _ _ _ h
  refine ⟨f,⟨l.state,l.ptr,l.size,f.low,f.mask⟩,x,?_⟩
  refine Eq.mp (congrArg (fun P : Region => P m) ?_) h
  simp only [fieldsAt,rootsAt,cells,sep_emp,Spare.atSlots,SpareLive.atMem,
    SpareFrame.atMem,liveSlot,idleLive,waiting,plan,fixed,dynamic,pool]
  ac_rfl

theorem finish_request {q : σ} {ms : Std.HashSet Nat} {f : SpareFrame} {ext : Region}
    (mem : (fieldsAt c.pass (c.frame fs.length)
        (((c.plan a fs f).prepare (.ofNat 64 (marksToBitmask ms))).finish) ⋆
      (rootsAt c.pass (RootStack.top c.spec a.roots.size) (RootStack.top c.spec c.count)
        ⟨.ofNat 64 a.live.size,0,.ofNat 64 (marksToBitmask ms)⟩ (RootStack.top c.spec a.roots.size+24) ⋆
      (c.states (dijkstraPush a q ms).1 ⋆
      ((liveSlot (c.slot a.live.size) (c.ptr q) 0 0 ⋆
        dfsSlot (c.frame fs.length) (.ofNat 64 a.live.size) 0) ⋆
        c.waiting n a fs (R ⋆ ext))))) m) :
    (c.request q (c.frame fs.length) a.live.size (used fs) ⋆
      (c.preserved n a fs q ms R ⋆ ext)) m := by
  refine Eq.mp (congrArg (fun P : Region => P m) ?_) mem
  have size : a.live.size + 1 + a.dead.size = a.live.size + a.dead.size + 1 := by omega
  simp only [fieldsAt,rootsAt,cells,sep_emp,Fields.finish,Fields.prepare,plan,waiting,request,
    ticket,preserved,fixed,dynamic,pool,dijkstraPush,Array.size_push,Array.toList_push,
    List.reverse_append,List.reverse_singleton,List.singleton_append,RootStack.heap,RootStack.used,
    RootStack.slot,liveSlot,List.length_cons,List.length_reverse,Array.length_toList,
    RootStack.top_next,slot_next,size,BitVec.ofNat_add,show BitVec.ofNat 64 1 = (1 : W) by rfl,
    show BitVec.ofNat 64 0 = (0 : W) by rfl]
  ac_rfl

end Search
end GenericLasso.Interned.Cross
