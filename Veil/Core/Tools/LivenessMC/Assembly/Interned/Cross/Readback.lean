module

public import Invariant
public import Stem
public import RootMemory
import all Lasso.SCC.DijkstraSCC
import all Kraken.Separation

/-! The accepting UPDATE leaves the entire DFS stack in place. The
root cursor identifies the top open range. Each of its positions is a
three-word live slot whose first word is the vertex key. -/

@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Stack Loop Boundary Std.ExtHashMap

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type u} {c : Search σ} {m : Mem 64} {R F : Region}

theorem Search.live_word {xs : List σ} (mem : (c.active xs ⋆ R) m)
    (i : Nat) (hi : i < xs.reverse.length) :
    Cell (c.slot i) (c.ptr xs.reverse[i]) m := by
  induction xs generalizing R with
  | nil => simp at hi
  | cons q qs ih =>
    rw [active,sep_assoc] at mem
    simp only [List.reverse_cons] at hi ⊢
    by_cases lt : i < qs.reverse.length
    · rw [List.getElem_append_left lt]
      rw [sep_comm_l] at mem
      exact ih mem lt
    · rw [List.getElem_append_right (Nat.le_of_not_lt lt)]
      simp only [List.length_append,List.length_reverse,List.length_singleton] at hi lt
      have eq : i = qs.length := by omega
      subst i
      simp only [List.length_reverse,Nat.sub_self,List.getElem_singleton]
      simp only [liveSlot,sep_assoc] at mem
      exact ⟨_,mem⟩

private theorem slot_link (c : Search σ) (f : Step σ) (i n : Nat)
    (mem : ((c.fields n f).atMem (c.frame i) ⋆ R) m) :
    Cell (c.frame i + 48) (c.slot f.pos) m := by
  simp only [Search.fields,SpareFrame.atMem,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (_+48) _)] at mem
  exact ⟨_,mem⟩

private theorem follow {fs : List (Step σ)} (mem : (c.stack fs ⋆ R) m)
    (slots : ∀ f ∈ fs, Cell (c.slot f.pos) (c.ptr f.state) m) :
    Witness.walk m c.ptr (c.cursor fs) (fs.map (·.state)) := by
  induction fs generalizing R with
  | nil => trivial
  | cons f fs ih =>
    simp only [Search.stack,sep_assoc] at mem
    refine ⟨_,slot_link c f _ _ mem,slots f List.mem_cons_self,?_⟩
    rw [sep_comm_l _ (c.stack _),sep_comm_l _ (c.stack _)] at mem
    have tail := ih mem (fun x hx => slots x (List.mem_cons_of_mem _ hx))
    cases fs with
    | nil => trivial
    | cons x xs =>
      simpa only [Search.cursor,List.length_cons,Nat.succ_sub_one,Search.frame_next,
        BitVec.add_sub_cancel] using tail

variable [BEq σ] [Hashable σ] [Inhabited σ]
    {a : DijkstraAux σ} {fs : List (Step σ)} {f : Step σ}

def start (a : DijkstraAux σ) : Nat := a.rangeStart (a.roots.size-1)

omit [Inhabited σ] in
private theorem read_root (openRoots : 0 < a.roots.size)
    (mem : (RootStack.heap c.spec a.roots.toList.reverse c.count ⋆ R) m) :
    Cell (RootStack.top c.spec a.roots.size - 24) (.ofNat 64 (start a)) m := by
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp
    (show a.roots.back? ≠ none from fun e => by
      have empty := Array.back?_eq_none_iff.mp e
      simp [empty] at openRoots)
  obtain ⟨ys,hy⟩ := Array.back?_eq_some_iff.mp hr
  simp only [RootStack.heap,hy,Array.toList_push,List.reverse_append,
    List.reverse_singleton,List.singleton_append,RootStack.used,List.length_reverse,
    Array.length_toList,sep_assoc] at mem
  have idx : a.roots.size-1 = ys.size := by simp [hy]
  have low : start a = r.root := by
    rw [start,DijkstraAux.rangeStart,idx,hy,Array.getElem!_push_eq]
  rw [low,hy,Array.size_push,RootStack.top_next,BitVec.add_sub_cancel]
  exact (RootStack.slot_read mem).1

omit [Inhabited σ] in
theorem Search.explored {fs : List (Step σ)} {marks : Nat}
    (mem : (c.loop marks a fs R ⋆ F) m) :
    Cell (c.pass+152) (.ofNat 64 (a.live.size+a.dead.size)) m := by
  simp only [loop,dynamic,sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+152) _)] at mem
  exact ⟨_,mem⟩

theorem Invariant.count (inv : Invariant c a fs) : a.live.size + a.dead.size < 2 ^ 64 := by
  have n := inv.budget
  have v := c.d.vertices
  have h := c.d.room
  omega

private theorem span (p : W) {n : Nat} {stride : W} (fit : n * stride.toNat < 2 ^ 64)
    (small : n < 2 ^ 64) : (endAt p n stride - p).toNat = n * stride.toNat := by
  rw [endAt,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_mul,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt fit]

/-- Every address here is a public field of the search ABI, a frame
link, or a live slot reached from those fields. -/
structure Readback (c : Search σ) (a : DijkstraAux σ) (f : Step σ) (fs : List (Step σ))
    (m : Mem 64) : Prop where
  count : Cell (c.pass+152) (.ofNat 64 (a.live.size+a.dead.size)) m
  fits : a.live.size + a.dead.size < 2 ^ 64
  base : Cell (c.pass+24) c.dfs m
  frames : (c.cursor (f::fs) - c.dfs).toNat = fs.length * 80
  walk : Witness.walk m c.ptr (c.cursor (f::fs)) ((f::fs).map (·.state))
  path : (f::fs).map (·.state) ⊆ c.d.keys
  rootTop : Cell (c.pass+112) (RootStack.top c.spec a.roots.size) m
  lo : Cell (RootStack.top c.spec a.roots.size - 24) (.ofNat 64 (start a)) m
  lt : start a < a.live.size
  liveEnd : Cell (c.pass+48) (c.slot a.live.size) m
  liveSize : Cell (c.pass+64) (.ofNat 64 a.live.size) m
  bytes : (c.slot a.live.size - c.live).toNat = a.live.size * 24
  active : ∀ i, i < a.live.size → Cell (c.slot i) (c.ptr a.live[i]!) m
  hint : ∀ v, v ∈ dijkstraSccHint a ↔
    ∃ i, start a ≤ i ∧ i < a.live.size ∧ a.live[i]! = v
  known : ∀ v ∈ dijkstraSccHint a, v ∈ c.d.keys

/-- The path builder owns the status words while it performs BFS.
Keep the stack and live cells used for decoding separate from them. -/
def Search.saved (c : Search σ) (marks : Nat) (a : DijkstraAux σ) (fs : List (Step σ)) :=
  c.fixed marks ⋆ (c.dynamic a ⋆ (c.active a.live.toList.reverse ⋆
    (RootStack.heap c.spec a.roots.toList.reverse c.count ⋆ c.stack fs)))

def Search.reusable (c : Search σ) (a : DijkstraAux σ) (fs : List (Step σ)) :=
  c.states a ⋆ (c.pool (used fs) ⋆ (c.spareSlots a.live.size ⋆
    (c.spareFrames fs.length ⋆ c.spareRows (used fs))))

omit [Inhabited σ] in
theorem Search.detach (c : Search σ) (marks : Nat) (a : DijkstraAux σ)
    (fs : List (Step σ)) (R : Region) :
    c.loop marks a fs R = c.saved marks a fs ⋆ (c.reusable a fs ⋆ R) := by
  unfold loop component saved reusable
  ac_rfl

variable [LawfulBEq σ]

theorem Search.read_saved {marks : Nat} (inv : Invariant c a (f::fs))
    (mem : (c.saved marks a (f::fs) ⋆ F) m) : Readback c a f fs m := by
  have pos := inv.open_roots
  have cells (i : Nat) (hi : i < a.live.size) : Cell (c.slot i) (c.ptr a.live[i]!) m := by
    simp only [saved,sep_assoc] at mem
    repeat rw [sep_comm_l _ (c.active _)] at mem
    simpa only [List.reverse_reverse,Array.getElem_toList,getElem!_pos a.live i hi] using
      live_word (xs := a.live.toList.reverse) mem i (by simp [hi])
  have known (i : Nat) (hi : i < a.live.size) : a.live[i]! ∈ c.d.keys := by
    apply inv.live
    rw [getElem!_pos a.live i hi]
    simp
  have domain (v : σ) : v ∈ dijkstraSccHint a ↔
      ∃ i, start a ≤ i ∧ i < a.live.size ∧ a.live[i]! = v := by
    rw [dijkstraSccHint_eq_top_range _ pos,DijkstraAux.mem_range_iff]
    have right : a.rangeEnd (a.roots.size-1) = a.live.size := by
      rw [DijkstraAux.rangeEnd,ite_eq_right (by omega)]
    rw [right,Nat.min_self]
    rfl
  have vertices := c.d.vertices
  have height := inv.height
  have depth := inv.stack_size
  unfold count at height
  simp only [List.length_cons] at depth
  refine ⟨?_,inv.count,?_,?_,?_,?_,?_,?_,inv.roots.rootsLt (a.roots.size-1) (by omega),
    ?_,?_,?_,cells,domain,?_⟩
  · simp only [saved,dynamic,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+152) _)] at mem
    exact ⟨_,mem⟩
  · simp only [saved,fixed,sep_assoc] at mem
    exact ⟨_,mem⟩
  · simp only [cursor,List.length_cons,Nat.succ_sub_one,frame]
    exact span _ (by change fs.length * 80 < 2 ^ 64; omega) (by omega)
  · simp only [saved,sep_assoc] at mem
    repeat rw [sep_comm_l _ (c.stack _)] at mem
    apply follow mem
    intro x hx
    obtain ⟨lt,eq⟩ := inv.sync.1 _ hx
    rw [←eq]
    exact cells _ lt
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨lt,eq⟩ := inv.sync.1 _ hx
    rw [←eq]
    exact known _ lt
  · simp only [saved,dynamic,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+112) _)] at mem
    exact ⟨_,mem⟩
  · simp only [saved,sep_assoc] at mem
    repeat rw [sep_comm_l _ (RootStack.heap _ _ _)] at mem
    exact read_root pos mem
  · simp only [saved,dynamic,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+48) _)] at mem
    exact ⟨_,mem⟩
  · simp only [saved,dynamic,sep_assoc] at mem
    repeat rw [sep_comm_l _ (wordAt (c.pass+64) _)] at mem
    exact ⟨_,mem⟩
  · exact span _ (by change a.live.size * 24 < 2 ^ 64; omega) (by omega)
  · intro v hv
    obtain ⟨i,_,lt,rfl⟩ := (domain v).mp hv
    exact known _ lt

theorem Search.readback {marks : Nat} (inv : Invariant c a (f::fs))
    (mem : (c.loop marks a (f::fs) R ⋆ F) m) : Readback c a f fs m := by
  rw [detach,sep_assoc] at mem
  exact read_saved inv mem

end GenericLasso.Interned.Cross
