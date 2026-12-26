module

public import RequestMemory
import all CallerMemory
import all Lasso.SCC.DijkstraSCC
import all Kraken.Separation

/-! A provider gives back an expansion at the current pair of pool cursors.
The crossing only reserves those rows until the matching DFS pop. -/
@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Stack Loop Push Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace Reply

def fields (p f size edges labels cap nextEdges nextLabels : W) :=
  cells [(f+24,size),(p+88,cap),(f+32,edges),(f+40,labels),(p+80,nextLabels),(p+72,nextEdges)]

def Writes (p f size edges labels cap : W) (m : Mem 64) (Q : Region) : Prop :=
  let m₁ := write m (p+88) (cap-size)
  let m₂ := write m₁ (p+80) (labels+(size <<< 3))
  let m₃ := write m₂ (p+72) (edges+(size <<< 4))
  Cell (f+24) size m ∧ Cell (p+88) cap m ∧
  Cell (f+32) edges m₁ ∧ Cell (f+40) labels m₁ ∧ Cell (p+80) labels m₁ ∧
  Cell (p+72) edges m₂ ∧ Q m₃

theorem access {p f size edges labels cap : W} {m : Mem 64} {R : Region}
    (mem : (fields p f size edges labels cap edges labels ⋆ R) m) :
    Writes p f size edges labels cap m (fields p f size edges labels (cap-size)
      (edges+(size <<< 4)) (labels+(size <<< 3)) ⋆ R) := by
  unfold fields at mem
  have a := (Push.field 1 mem).2 (cap-size)
  have b := (Push.field 4 a).2 (labels+(size <<< 3))
  exact ⟨(Push.field 0 mem).1,(Push.field 1 mem).1,(Push.field 2 a).1,
    (Push.field 3 a).1,(Push.field 4 a).1,(Push.field 5 b).1,
    (Push.field 5 b).2 (edges+(size <<< 4))⟩

end Reply

namespace Search
variable {σ : Type u} (c : Search σ)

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

variable [BEq σ] [Hashable σ] {g : Graph σ} {a : DijkstraAux σ} {fs : List (Step σ)}
    {q : σ} {ms : Std.HashSet Nat} {m : Mem 64} {F R ext : Region}

theorem retain (size : used fs + (g.expand q).1.size ≤ c.capacity)
    (mem : (F ⋆ (c.response q (c.frame fs.length) a.live.size (used fs) (g.expand q) ⋆
       (c.preserved g.count a fs q ms R ⋆ ext))) m) :
    Reply.Writes c.pass (c.frame fs.length) (.ofNat 64 (g.expand q).1.size) (c.edge (used fs))
      (c.label (used fs)) (c.free (used fs)) m
      (F ⋆ c.loop g.count (dijkstraPush a q ms).1
        (g.frame q a.live.size (marksToBitmask ms) :: fs) (R ⋆ ext)) := by
  let i := used fs
  let d := c.frame fs.length
  let b := (dijkstraPush a q ms).1
  let j := (g.expand q).1.size
  let held := F ⋆ (c.fixed g.count ⋆ (c.dynamic b ⋆ (c.component b ⋆
    (dfsSlot d (.ofNat 64 a.live.size) 0 ⋆ (wordAt (d+16) 0 ⋆
    (wordAt (d+48) (c.slot a.live.size) ⋆ (wordAt (d+56) (.ofNat 64 (marksToBitmask ms)) ⋆
    (wordAt (d+64) (.ofNat 64 a.live.size) ⋆ (wordAt (d+72) (c.free i) ⋆
    (c.row i (g.expand q).1 (g.expand q).2.1 ⋆
    (c.stack fs ⋆ (c.spareFrames (fs.length+1) ⋆ (c.spareRows (i+j) ⋆ (R ⋆ ext))))))))))))))
  have pre : (Reply.fields c.pass d (.ofNat 64 j) (c.edge i) (c.label i) (c.free i)
      (c.edge i) (c.label i) ⋆ held) m := by
    refine Eq.mp (congrArg (fun P : Region => P m) ?_) mem
    simp only [Reply.fields,cells,sep_emp,held,component,response,ticket,pool,preserved,
      i,d,b,j,dijkstraPush,Array.size_push,Array.toList_push,List.reverse_append,
      List.reverse_singleton,List.singleton_append,active,List.length_reverse,Array.length_toList]
    ac_rfl
  have post := Reply.access pre
  refine Eq.mp (congrArg (Reply.Writes c.pass d (.ofNat 64 j) (c.edge i) (c.label i) (c.free i) m) ?_) post
  simp only [Reply.fields,cells,sep_emp,held,loop,stack,fields,SpareFrame.atMem,
    pool,Graph.frame,used,List.length_cons,i,d,b,j,bump_label,bump_free _ _ _ size,bump_edge,
    show BitVec.ofNat 64 0 = (0 : W) by rfl]
  ac_rfl

end Search
end GenericLasso.Interned.Cross
