module

public import Invariant
public import RootMemory
import all Lasso.SCC.DijkstraSCC
import all Lasso.SCC.LiveStack
import all Stack
import all Flush
import all Kraken.Separation

/-! Flushing a suffix reads the live stack in reverse order. Every
status is changed to DEAD before the slot is returned to the free pool. -/
@[expose] public section

namespace GenericLasso.Interned.Cross.Search
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]
    {c : Search σ} {a : DijkstraAux σ} {fs : List (Step σ)} {R : Region} {m : Mem 64}

omit [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ] in
private theorem release {q : σ} {n : Nat} (lt : n < c.count)
    (mem : (liveSlot (c.slot n) (c.ptr q) 0 0 ⋆ c.spareSlots (n+1)) m) :
    c.spareSlots n m := by
  rw [spareSlots,slot_next] at mem
  rw [spareSlots,show c.count-n = c.count-(n+1)+1 by omega]
  exact reserve_pop SpareLive.atMem 24 _ _ ⟨c.ptr q,0,0⟩ _ mem

private def storage (c : Search σ) (vs : Array σ) (idx : Std.HashMap σ Nat)
    (dead : Std.HashSet σ) : Region :=
  statusAt c.ptr (status idx dead) c.d.keys ⋆ (c.active vs.toList.reverse ⋆ c.spareSlots vs.size)

private theorem retire (pos : Nat) (vs : Array σ) (idx : Std.HashMap σ Nat)
    (dead : Std.HashSet σ) (covers : vs.toList ⊆ c.d.keys)
    (bound : pos ≤ vs.size) (room : vs.size ≤ c.count)
    (mem : (storage c vs idx dead ⋆ R) m) :
    let out := liveFlush vs idx dead pos
    ∃ m', Flush.Sweep (c.slot pos) (c.slot vs.size) m m' ∧
      (storage c out.1 out.2.1 out.2.2 ⋆ R) m' := by
  induction vs, idx, dead using liveFlush.induct (pos := pos) generalizing m with
  | case1 vs idx dead gt empty =>
    simp [Array.back?_eq_none_iff.mp empty] at gt
  | case3 vs idx dead done =>
    rw [liveFlush,ite_eq_right done,show pos = vs.size by omega]
    exact ⟨_,.done,mem⟩
  | case2 vs idx dead gt q hb ih =>
    obtain ⟨ys,rfl⟩ := Array.back?_eq_some_iff.mp hb
    rw [Array.toList_push] at covers
    rw [Array.size_push] at gt room bound
    rw [Array.pop_push] at ih
    have same : ∀ x, q ≠ x → status (idx.erase q) (dead.insert q) x = status idx dead x := by
      intro x ne
      simp [status, Std.HashMap.getElem?_erase, Std.HashSet.contains_insert, ne]
    obtain ⟨F,before,after⟩ := focus c.d.unique (show q ∈ c.d.keys from covers (by simp)) c.ptr same
    have marked : status (idx.erase q) (dead.insert q) q = -1 := by simp [status]
    rw [storage,before,Array.toList_push,List.reverse_append,List.reverse_singleton,
      List.singleton_append,active,List.length_reverse,Array.length_toList,Array.size_push] at mem
    simp only [sep_assoc] at mem
    have next : (storage c ys (idx.erase q) (dead.insert q) ⋆ R) (write m (c.ptr q) (-1)) := by
      rw [storage,after,marked]
      simp only [sep_assoc]
      have work := Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ (-1 : W).toInt
      rw [sep_comm_l _ (c.active _), ←sep_assoc _ (c.spareSlots _)] at work
      exact sep_mono (fun _ x => x) (fun _ h => sep_mono (fun _ x => x)
        (fun _ h => sep_mono (fun _ x => x) (fun _ h => sep_mono
          (fun _ y => release room y) (fun _ x => x) h) h) h) work
    obtain ⟨m',run,post⟩ := ih (fun _ hv => covers (List.mem_append_left _ hv))
      (by omega) (by omega) next
    unfold liveFlush
    simp only [Array.size_push,gt,ite_true,hb,Array.pop_push]
    refine ⟨m',.step (Ne.symm (c.slot_ne gt room)) ?_ ⟨_,mem⟩ ?_,post⟩
    · rw [slot_next,BitVec.add_sub_cancel]
      repeat rw [sep_comm_l _ (liveSlot _ _ _ _)] at mem
      rw [liveSlot,sep_assoc,sep_assoc] at mem
      exact ⟨_,mem⟩
    · rwa [slot_next,BitVec.add_sub_cancel]

variable [Inhabited σ]

theorem flush (h : Invariant c a fs) {r : RootEntry} (top : a.roots.back? = some r)
    {pos : Nat} (eq : pos = r.root) (bound : pos ≤ a.live.size)
    (mem : (c.component a ⋆ R) m) :
    ∃ m', Flush.Sweep (c.slot pos) (c.slot a.live.size) m m' ∧
      (c.component (dijkstraPop a pos).1 ⋆ R) m' := by
  have cap := Nat.lt_of_le_of_lt h.roots_size h.height
  obtain ⟨rs,eqs⟩ := Array.back?_eq_some_iff.mp top
  rw [component,sep_assoc,sep_assoc,sep_assoc,eqs,Array.toList_push,List.reverse_append,
    List.reverse_singleton,List.singleton_append] at mem
  rw [eqs,Array.size_push] at cap
  repeat rw [sep_comm_l _ (RootStack.heap _ _ _)] at mem
  have work := RootStack.uncons (by simp; omega) mem
  have pre : (storage c a.live a.liveIndex a.dead ⋆
      (RootStack.heap c.spec rs.toList.reverse c.count ⋆ R)) m := by
    simp only [storage,sep_assoc]
    repeat rw [sep_comm_l _ (RootStack.heap _ _ _)]
    simp only [states] at work
    exact work
  obtain ⟨m',run,post⟩ := retire pos _ _ _ h.live bound (Nat.le_of_lt h.height) pre
  refine ⟨m',run,?_⟩
  simp only [component,states,dijkstraPop,top,ite_eq_left eq,sep_assoc]
  rw [eqs,Array.pop_push]
  simpa only [storage,sep_assoc] using post

end GenericLasso.Interned.Cross.Search
