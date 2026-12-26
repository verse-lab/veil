module

public import FlushMemory
import all PassReclaim
import all Lasso.SCC.DijkstraSCC
import all Lasso.SCC.LiveStack
import all Kraken.Separation

/-! A Dijkstra pop always releases a frame and its row, even when the
vertex remains live in an older open component. Only the root case
also pops the root entry and flushes the corresponding live suffix. -/

@[expose] public section

namespace GenericLasso.Interned.Cross.Search
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {σ : Type u} {c : Search σ} {fs : List (Step σ)} {f : Step σ} {marks : Nat}
    {R Z : Region} {m : Mem 64}

private theorem length (xs : Array σ) (i : Nat) :
    (Scan.pairs xs #[] i).length = xs.size-i := by
  rw [Scan.pairs]
  split
  · rw [List.length_cons,length xs (i+1)]
    omega
  · simp;omega
termination_by xs.size-i

private theorem rows (c : Search σ) (n : Nat) (f : Step σ)
    (size : f.succMarks.size = f.succ.size) (bound : n + f.succ.size ≤ c.capacity)
    (m : Mem 64) (mem : (c.row n f.succ f.succMarks ⋆ c.spareRows (n+f.succ.size)) m) :
    c.spareRows n m := by
  rw [row,spareRows,sep_assoc,sep_comm_l _ (idleEdges _ _),←sep_assoc] at mem
  refine sep_mono ?_ ?_ mem
  · intro m h
    refine Loop.shrink (Scan.packed c.ptr) (fun (x : W × W) p => wordAt p x.1 ⋆ wordAt (p+8) x.2)
      16 (by intro;rfl) ?_ _ c.edges n _ _ (by simp [length]) bound m h
    rintro p ⟨q,b⟩ zs mem block
    rw [Scan.packed,←sep_assoc] at block
    exact ⟨⟨c.ptr q,.ofNat 64 b⟩,block⟩
  · intro m h
    refine Loop.shrink wordsAt (fun (x : W) p => wordAt p x) 8 (by intro;rfl) ?_
      _ c.labels n _ _ (by simp [size]) bound m h
    exact fun _ x _ _ block => ⟨x,block⟩

private theorem frame_release (c : Search σ) (k : Nat) (x : SpareFrame) (lt : k < c.count)
    (m : Mem 64) (mem : (x.atMem (c.frame k) ⋆ c.spareFrames (k+1)) m) :
    c.spareFrames k m := by
  rw [spareFrames,show c.count-k = c.count-(k+1)+1 by omega]
  rw [spareFrames,c.frame_next] at mem
  exact reserve_pop _ _ _ _ x _ mem

variable [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]
    {a : DijkstraAux σ}

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem pop_read (h : Invariant c a (f::fs)) (mem : (c.loop marks a (f::fs) R ⋆ Z) m) :
    let ptr := RootStack.top c.spec a.roots.size
    ∃ r : RootEntry, a.roots.back? = some r ∧
      Cell (c.pass+112) ptr m ∧ Cell (ptr-24) (.ofNat 64 r.root) m ∧
      Cell (c.frame fs.length+64) (.ofNat 64 f.pos) m ∧
      (BitVec.ofNat 64 r.root = BitVec.ofNat 64 f.pos ↔ f.pos = r.root) := by
  intro ptr
  obtain ⟨r,top⟩ := Option.ne_none_iff_exists'.mp
    (show a.roots.back? ≠ none from fun e => by
      have empty := Array.back?_eq_none_iff.mp e
      have := h.open_roots
      simp [empty] at this)
  obtain ⟨rs,eq⟩ := Array.back?_eq_some_iff.mp top
  refine ⟨r,top,?_⟩
  simp only [loop,dynamic,component,stack,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+112) _)] at mem
  refine ⟨⟨_,mem⟩,?_⟩
  repeat rw [sep_comm_l _ (RootStack.heap _ _ _)] at mem
  have access := mem
  rw [eq,Array.toList_push,List.reverse_append,List.reverse_singleton,List.singleton_append,
    RootStack.heap,RootStack.used,sep_assoc,sep_assoc] at access
  have root := (RootStack.slot_read access).1
  simp only [List.length_reverse,Array.length_toList] at root
  refine ⟨?_,?_⟩
  · simpa only [ptr,eq,Array.size_push,RootStack.top_next,BitVec.add_sub_cancel] using root
  simp only [fields,SpareFrame.atMem,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.frame _+64) _)] at mem
  refine ⟨⟨_,mem⟩,?_⟩
  have bound := (h.fits r (by simp [eq])).1
  have le := (h.sync.1 _ List.mem_cons_self).1
  have size := h.height
  have room : c.count * 80 < 2 ^ 64 := c.d.vertices
  rw [←BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

def pending (c : Search σ) (marks : Nat) (a : DijkstraAux σ) (f : Step σ)
    (fs : List (Step σ)) (R : Region) :=
  c.fixed marks ⋆ (wordAt (c.pass+48) (c.slot f.pos) ⋆
    (wordAt (c.pass+64) (.ofNat 64 a.live.size) ⋆
    (wordAt (c.pass+112) (RootStack.top c.spec a.roots.size - 24) ⋆
     (wordAt (c.pass+152) (.ofNat 64 (a.live.size+a.dead.size)) ⋆
     (c.pool (used (f::fs)) ⋆ (c.stack (f::fs) ⋆
     (c.spareFrames (f::fs).length ⋆ (c.spareRows (used (f::fs)) ⋆ R))))))))

omit [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ] in
theorem pop_prepare (mem : (c.loop marks a (f::fs) R ⋆ Z) m) :
    let after := write m (c.pass+112) (RootStack.top c.spec a.roots.size - 24)
    Cell (c.pass+48) (c.slot a.live.size) after ∧
    Cell (c.frame fs.length+48) (c.slot f.pos) after ∧
    (Z ⋆ (c.component a ⋆ c.pending marks a f fs R))
      (write after (c.pass+48) (c.slot f.pos)) := by
  intro after
  simp only [loop,dynamic,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+112) _)] at mem
  have one := Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩
    (RootStack.top c.spec a.roots.size - 24).toInt
  repeat rw [sep_comm_l _ (wordAt (c.pass+48) _)] at one
  refine ⟨⟨_,one⟩,?_,?_⟩
  · simp only [stack,fields,SpareFrame.atMem,sep_assoc] at one
    repeat rw [sep_comm_l _ (wordAt (c.frame _+48) _)] at one
    exact ⟨_,one⟩
  have two := Mem.storeInt_sep _ 8 _ _ _ ⟨one,Int.toBytes_length _ _⟩ (c.slot f.pos).toInt
  change (wordAt (c.pass+48) (c.slot f.pos) ⋆
    (wordAt (c.pass+112) (RootStack.top c.spec a.roots.size - 24) ⋆ _)) _ at two
  unfold pending
  refine Eq.mp ?_ two
  apply congrArg (fun T : Region => T (write after (c.pass+48) (c.slot f.pos)))
  ac_rfl

theorem pop_commit (h : Invariant c a (f::fs)) {r : RootEntry} (top : a.roots.back? = some r)
    (eq : f.pos = r.root)
    (mem : (Z ⋆ (c.component (dijkstraPop a f.pos).1 ⋆ c.pending marks a f fs R)) m) :
    Cell (c.frame fs.length+64) (.ofNat 64 f.pos) m ∧
    Cell (c.pass+64) (.ofNat 64 a.live.size) m ∧
    (c.loop marks (dijkstraPop a f.pos).1 (f::fs) R ⋆ Z)
      (write m (c.pass+64) (.ofNat 64 f.pos)) := by
  unfold pending at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+64) _)] at mem
  refine ⟨?_,⟨_,mem⟩,?_⟩
  · simp only [stack,fields,SpareFrame.atMem,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.frame _+64) _)] at mem
    exact ⟨_,mem⟩
  have bound : f.pos ≤ a.live.size := Nat.le_of_lt (h.sync.1 _ List.mem_cons_self).1
  have height : (dijkstraPop a f.pos).1.live.size = f.pos := by
    simp only [dijkstraPop,top,ite_eq_left eq]
    exact liveFlush_size _ _ _ _ bound
  have popped : RootStack.top c.spec (dijkstraPop a f.pos).1.roots.size =
      RootStack.top c.spec a.roots.size - 24 := by
    obtain ⟨rs,e⟩ := Array.back?_eq_some_iff.mp top
    simp only [dijkstraPop,top,ite_eq_left eq]
    simp only [e,Array.size_push,Array.pop_push,
      RootStack.top_next,BitVec.add_sub_cancel]
  have put := Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ (BitVec.ofNat 64 f.pos).toInt
  change (wordAt (c.pass+64) (.ofNat 64 f.pos) ⋆ _) _ at put
  rw [loop,dynamic,h.retire.2,height,popped]
  refine Eq.mp ?_ put
  apply congrArg (fun T : Region => T (write m (c.pass+64) (.ofNat 64 f.pos)))
  ac_rfl

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem pop_reclaim (h : Invariant c a (f::fs)) {b : DijkstraAux σ}
    (mem : (c.loop marks b (f::fs) R ⋆ Z) m) :
    let k := c.frame fs.length
    let n := used fs
    let e := n + f.succ.size
    let m₁ := write m (c.pass+72) (c.edge n)
    let m₂ := write m₁ (c.pass+80) (c.label n)
    let m₃ := write m₂ (c.pass+88) (c.free n)
    Cell (k+32) (c.edge n) m ∧ Cell (c.pass+72) (c.edge e) m ∧
    Cell (k+40) (c.label n) m₁ ∧ Cell (c.pass+80) (c.label e) m₁ ∧
    Cell (k+72) (c.free n) m₂ ∧ Cell (c.pass+88) (c.free e) m₂ ∧
    Cell (c.pass+24) c.dfs m₃ ∧ (c.loop marks b fs R ⋆ Z) m₃ := by
  intro k n e m₁ m₂ m₃
  simp only [loop,pool,stack,used,List.length_cons,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+72) _)] at mem
  refine ⟨?_,⟨_,mem⟩,?_⟩
  · simp only [fields,SpareFrame.atMem,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.frame _+32) _)] at mem
    exact ⟨_,mem⟩
  have one := Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ (c.edge n).toInt
  repeat rw [sep_comm_l _ (wordAt (c.pass+80) _)] at one
  refine ⟨?_,⟨_,one⟩,?_⟩
  · simp only [fields,SpareFrame.atMem,sep_assoc] at one
    repeat rw [sep_comm_l _ (wordAt (c.frame _+40) _)] at one
    exact ⟨_,one⟩
  have two := Mem.storeInt_sep _ 8 _ _ _ ⟨one,Int.toBytes_length _ _⟩ (c.label n).toInt
  repeat rw [sep_comm_l _ (wordAt (c.pass+88) _)] at two
  refine ⟨?_,⟨_,two⟩,?_⟩
  · simp only [fields,SpareFrame.atMem,sep_assoc] at two
    repeat rw [sep_comm_l _ (wordAt (c.frame _+72) _)] at two
    exact ⟨_,two⟩
  have three := Mem.storeInt_sep _ 8 _ _ _ ⟨two,Int.toBytes_length _ _⟩ (c.free n).toInt
  change (wordAt (c.pass+88) (c.free n) ⋆
    (wordAt (c.pass+80) (c.label n) ⋆ (wordAt (c.pass+72) (c.edge n) ⋆ _))) m₃ at three
  refine ⟨?_,?_⟩
  · simp only [fixed,sep_assoc] at three
    repeat rw [sep_comm_l _ (wordAt (c.pass+24) _)] at three
    exact ⟨_,three⟩
  let T := c.fixed marks ⋆ (c.dynamic b ⋆ (c.pool n ⋆ (c.component b ⋆
    (c.stack fs ⋆ (R ⋆ Z)))))
  have split : (((c.fields n f).atMem k ⋆ c.spareFrames (fs.length+1)) ⋆
      ((c.row n f.succ f.succMarks ⋆ c.spareRows e) ⋆ T)) m₃ := by
    refine Eq.mp ?_ three
    apply congrArg (fun U : Region => U m₃)
    unfold T pool k e n
    ac_rfl
  have depth := Nat.lt_of_le_of_lt h.stack_size h.height
  rw [List.length_cons] at depth
  have room := Nat.le_trans (Nat.le_add_right _ _) h.room
  rw [used] at room
  have smaller : (c.spareFrames fs.length ⋆ (c.spareRows n ⋆ T)) m₃ :=
    sep_mono (frame_release c fs.length _ (by omega))
      (fun _ x => sep_mono (rows c n f (h.rows _ List.mem_cons_self).labels room)
      (fun _ y => y) x) split
  refine Eq.mp ?_ smaller
  apply congrArg (fun U : Region => U m₃)
  unfold T n loop
  ac_rfl

end GenericLasso.Interned.Cross.Search
