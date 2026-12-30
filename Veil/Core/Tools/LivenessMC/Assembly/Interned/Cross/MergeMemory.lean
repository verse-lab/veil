module

public import Invariant
public import RootMemory
import all Lasso.SCC.DijkstraSCC
import all Lasso.SCC.LiveStack
import all Kraken.Separation

/-! A back edge updates only the open-root suffix and the root cursor.
All other discovery and DFS records, including the row, stay in place. -/

@[expose] public section

namespace GenericLasso.Interned.Cross.Search
open GenericLace.Native Lasso Stack Loop Std.ExtHashMap

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type u} [BEq σ] [Hashable σ] {c : Search σ}
    {a b : DijkstraAux σ} {q : σ} {ms : Std.HashSet Nat} {n : Nat} {accept : Bool}
    {f : Step σ} {fs : List (Step σ)} {R Z : Region} {m : Mem 64}

def rootHeap (c : Search σ) (a : DijkstraAux σ) :=
  RootStack.heap c.spec a.roots.toList.reverse c.count

def rootCursor (c : Search σ) (a : DijkstraAux σ) :=
  RootStack.top c.spec a.roots.size

def during (c : Search σ) (n : Nat) (a : DijkstraAux σ) (fs : List (Step σ)) (R : Region) :=
  c.fixed n ⋆ (c.dynamic a ⋆ (c.pool (used fs) ⋆
    (c.states a ⋆ (c.active a.live.toList.reverse ⋆ (c.spareSlots a.live.size ⋆
    (c.stack fs ⋆ (c.spareFrames fs.length ⋆ (c.spareRows (used fs) ⋆ R))))))))

theorem merge_split (mem : (c.loop n a fs R ⋆ Z) m) :
    Cell (c.pass+96) c.spec m ∧
    Cell (c.pass+112) (c.rootCursor a) m ∧
    Cell (c.pass+104) (.ofNat 64 ((1 <<< n)-1)) m ∧
    (Z ⋆ (c.rootHeap a ⋆ c.during n a fs R)) m := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [loop,fixed,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+96) _)] at mem
    exact ⟨_,mem⟩
  · simp only [loop,dynamic,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+112) _)] at mem
    exact ⟨_,mem⟩
  · simp only [loop,fixed,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+104) _)] at mem
    exact ⟨_,mem⟩
  · refine Eq.mp ?_ mem
    apply congrArg (fun T : Region => T m)
    unfold loop during rootHeap component
    ac_rfl

theorem merge_commit (eq : dijkstraUpdate n a ms q = (b,accept))
    (mem : (Z ⋆ (c.rootHeap b ⋆ c.during n a fs R)) m) :
    Cell (c.pass+112) (c.rootCursor a) m ∧
    (c.loop n b fs R ⋆ Z) (write m (c.pass+112) (c.rootCursor b)) := by
  have same := dijkstraUpdate_fields n a ms q
  rw [eq] at same
  obtain ⟨vertices,index,dead⟩ := same
  dsimp only at vertices index dead
  simp only [during,dynamic,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+112) _)] at mem
  refine ⟨⟨_,mem⟩,?_⟩
  have put := Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ (c.rootCursor b).toInt
  change (wordAt (c.pass+112) (c.rootCursor b) ⋆ _) _ at put
  refine Eq.mp ?_ put
  apply congrArg (fun T : Region => T (write m (c.pass+112) (c.rootCursor b)))
  unfold loop component states dynamic rootHeap rootCursor
  rw [vertices,index,dead]
  ac_rfl

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

theorem merge_bounds (h : Invariant c a (f::fs)) (live : dijkstraGetStatus a q = .live)
    (marks : n < 64) :
    c.count * 24 < 2 ^ 64 ∧ a.liveIndex.getD q 0 < 2 ^ 63 ∧
    (1 <<< n)-1 < 2 ^ 64 ∧ a.roots.toList.reverse.length ≤ c.count ∧
    a.roots.toList.reverse ≠ [] := by
  have cap : c.count * 80 < 2 ^ 64 := c.d.vertices
  have height := h.height
  have openRoot := h.open_roots
  have len := h.roots_size
  refine ⟨by omega,?_,?_,by simp;omega,?_⟩
  · rw [Std.HashMap.getD_eq_getD_getElem?]
    cases eq : a.liveIndex[q]? with
    | none =>
      have absent : ¬ a.liveIndex.contains q := by simpa using eq
      simp only [dijkstraGetStatus,liveStatusOf,absent,Bool.false_eq_true,ite_false] at live
      split at live <;> contradiction
    | some p =>
      have := (h.wf.bwd q p eq).1
      simp only [Option.getD_some]
      omega
  · rw [Nat.shiftLeft_eq,Nat.one_mul]
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) marks
    omega
  · intro empty
    have := congrArg List.length empty
    simp only [List.length_reverse,Array.length_toList,List.length_nil] at this
    omega

end GenericLasso.Interned.Cross.Search
