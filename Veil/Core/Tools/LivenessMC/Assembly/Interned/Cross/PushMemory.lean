module

public import Invariant
import all Lasso.SCC.DijkstraSCC
import all Stack
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Cross.Search
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ] {c : Search σ}
    {a : DijkstraAux σ} {fs : List (Step σ)} {R : Region} {m : Mem 64}

variable [Inhabited σ] in
theorem push (h : Invariant c a fs)
    (mem : (c.component a ⋆ (c.spareFrames fs.length ⋆ R)) m) :
    ∃ (l : SpareLive) (f : SpareFrame),
      (l.atMem (c.slot a.live.size) ⋆
       (f.atMem (c.frame fs.length) ⋆
       (c.states a ⋆ (c.active a.live.toList.reverse ⋆
       (c.spareSlots (a.live.size+1) ⋆ (RootStack.heap c.spec a.roots.toList.reverse c.count ⋆
       (c.spareFrames (fs.length+1) ⋆ R))))))) m := by
  have height := h.height
  have depth := h.stack_size
  rw [component,sep_assoc,sep_assoc,sep_assoc] at mem
  repeat rw [sep_comm_l _ (c.spareSlots _)] at mem
  rw [spareSlots,show c.count - a.live.size = c.count - (a.live.size+1) + 1 by omega] at mem
  obtain ⟨l,mem⟩ := reserve_take _ _ _ _ _ _ mem
  repeat rw [sep_comm_l _ (c.spareFrames _)] at mem
  rw [spareFrames,show c.count - fs.length = c.count - (fs.length+1) + 1 by omega] at mem
  obtain ⟨f,mem⟩ := reserve_take _ _ _ _ _ _ mem
  refine ⟨l,f,?_⟩
  rw [spareSlots,spareFrames,frame_next,slot_next]
  repeat rw [sep_comm_l _ (idleFrames _ _)]
  repeat rw [sep_comm_l _ (idleLive _ _)]
  repeat rw [sep_comm_l _ (f.atMem _)]
  repeat rw [sep_comm_l _ (l.atMem _)]
  repeat rw [sep_comm_l _ (reserve SpareLive.atMem _ _ _)] at mem
  repeat rw [sep_comm_l _ (f.atMem _)] at mem
  repeat rw [sep_comm_l _ (l.atMem _)] at mem
  exact mem

variable [LawfulBEq σ] [LawfulHashable σ]

theorem push_writes (c : Search σ) {q : σ} (marks : Std.HashSet Nat) (hq : q ∈ c.d.keys)
    (fresh : dijkstraGetStatus a q = .unknown) {d : W} {v : Spare}
    (mem : (c.states a ⋆ (v.atSlots (c.slot a.live.size) d ⋆ R)) m) :
    Writes (c.slot a.live.size) d (c.ptr q) (.ofNat 64 a.live.size) v m
      (c.states (dijkstraPush a q marks).1 ⋆
        ((liveSlot (c.slot a.live.size) (c.ptr q) 0 0 ⋆ dfsSlot d (.ofNat 64 a.live.size) 0) ⋆ R)) := by
  have same : ∀ x, q ≠ x → status (a.liveIndex.insert q a.live.size) a.dead x =
      status a.liveIndex a.dead x := by
    intro x hne
    simp [status, Std.HashMap.getElem?_insert, hne]
  obtain ⟨T,old,new⟩ := focus c.d.unique hq c.ptr same
  have updated : status (a.liveIndex.insert q a.live.size) a.dead q =
      BitVec.ofNat 64 a.live.size + 1 := by simp [status]
  rw [states,old,status_code,Invariant.fresh fresh,sep_assoc] at mem
  repeat rw [sep_comm_l _ (v.atSlots _ _)] at mem
  obtain ⟨one,two,three,four,five,six,post⟩ := writes (n := BitVec.ofNat 64 a.live.size) mem
  refine ⟨one,two,three,four,five,six,?_⟩
  simp only [states,dijkstraPush,new,updated,sep_assoc]
  repeat rw [sep_comm_l _ (wordAt (c.ptr q) _)] at post
  repeat rw [sep_comm_l _ T] at post
  rw [sep_comm_l] at post
  exact post

end GenericLasso.Interned.Cross.Search
