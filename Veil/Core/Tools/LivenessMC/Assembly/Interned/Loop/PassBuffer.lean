module

public import PassHistory
import all ParentMemory
import all Recorded
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFast

/-! The edge and mark buffers grow together at discovery and shrink
together when a component closes. All open ancestors retain their original
row positions, including when a row contains no edges. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Scan

variable {σ : Type u} {L : Type w} {d : Space σ} {cs : CompiledSpec σ L}
    {stack : Frames σ} {f : Frame σ Nat}

theorem smaller {α : Type u} (xs : Array α) {j n : Nat} (le : j ≤ n) :
    (xs.shrink n).shrink j = xs.shrink j := by
  apply Array.toList_inj.mp
  rw [Array.toList_shrink, Array.toList_shrink, Array.toList_shrink, List.take_take,
    Nat.min_eq_left le]

theorem prefix_push {α : Type u} (xs : Array α) (x : α) {n : Nat} (le : n ≤ xs.size) :
    (xs.push x).shrink n = xs.shrink n := by
  apply Array.toList_inj.mp
  rw [Array.toList_shrink, Array.toList_push, Array.toList_shrink,
    List.take_append_of_le_length (by simpa using le)]

theorem whole {α : Type u} (xs : Array α) : xs.shrink xs.size = xs := by
  apply Array.toList_inj.mp
  rw [Array.toList_shrink, List.take_of_length_le (by simp)]

theorem append_buffer (ss : Array (Array σ)) (os : Array (Array Nat)) (xs : Array σ)
    (ys : Array Nat) (sz : os.size = ss.size) :
    buffer (ss.push xs) (os.push ys) 0 = buffer ss os 0 ++ pairs xs ys 0 := by
  rw [buffer_split _ _ ss.size (by simp [sz]) (by simp) _ (by omega),
    prefix_push _ _ (by omega), prefix_push _ _ (by omega), whole,
    show os.shrink ss.size = os by rw [← sz,whole],
    buffer.eq_def (ss.push xs) (os.push ys) ss.size, dite_eq_left (by simp),
    Array.getElem_push_eq, Array.getElem?_eq_getElem (by simp [sz]),
    show (os.push ys)[ss.size]'(by simp [sz]) = ys by simp [← sz],
    buffer.eq_def _ _ (ss.size+1), dite_eq_right (by simp),List.append_nil]
  rfl

variable {ss : Array (Array σ)} {os : Array (Array Nat)} {bits : List W}

theorem offset_push (xs : Array σ) (ys : Array Nat) {i : Nat}
    (sz : os.size = ss.size) (le : i ≤ ss.size) :
    offset (ss.push xs) (os.push ys) i = offset ss os i := by
  rw [offset, prefix_push _ _ le, prefix_push _ _ (by omega)]
  rfl

theorem offset_full (sz : os.size = ss.size) :
    offset ss os ss.size = (buffer ss os 0).length := by
  rw [offset, whole, show os.shrink ss.size = os by rw [← sz,whole]]

theorem offset_shrink (ss : Array (Array σ)) (os : Array (Array Nat))
    {i j : Nat} (le : i ≤ j) :
    offset (ss.shrink j) (os.shrink j) i = offset ss os i := by
  rw [offset, smaller _ le, smaller _ le]
  rfl

structure Aligned (d : Space σ) (ss : Array (Array σ)) (os : Array (Array Nat))
    (bits : List W) (stack : Frames σ) : Prop where
  size : os.size = ss.size
  exactSize : bits.length = (buffer ss os 0).length
  allocation : bits.length ≤ ss.size * d.degree
  rows : ∀ f ∈ stack, ∃ h : f.val.pos < ss.size,
    ss[f.val.pos] = f.val.succ ∧
    offset ss os f.val.pos ≤ f.val.pos * d.degree ∧
    (bits.drop (offset ss os f.val.pos)).take f.val.succ.size = masks f

namespace Aligned

theorem row_stop (h : Aligned d ss os bits stack) (hf : f ∈ stack)
    {k : Nat} (below : f.val.pos < k) (inside : k ≤ ss.size) :
    offset ss os f.val.pos + f.val.succ.size ≤ offset ss os k := by
  obtain ⟨_,same,_,_⟩ := h.rows f hf
  let pre := ss.shrink k
  let opts := os.shrink k
  have bound : f.val.pos < pre.size := by simp only [pre,Array.size_shrink];omega
  have lens : opts.size = pre.size := by simp [pre,opts,h.size]
  have split := count_split lens (Nat.le_of_lt bound)
  rw [buffer.eq_def _ _ f.val.pos, dite_eq_left bound, List.length_append, pair_count,
    Nat.sub_zero] at split
  simp only [pre,opts,offset_shrink _ _ (Nat.le_of_lt below), Array.getElem_shrink,same] at split
  change _ ≤ (buffer (ss.shrink k) (os.shrink k) 0).length
  rw [split]
  omega

theorem extend (a : Aligned d ss os bits stack)
    (q : σ) (marks : Std.HashSet Nat) (out : Expansion σ)
    (size : out.val.1.size ≤ d.degree) :
    let fr := newFrame q ss.size marks out
    Aligned d (ss.push out.val.1) (os.push out.val.2.2) (bits ++ masks fr) (fr::stack) := by
  intro fr
  have length : (masks fr).length = out.val.1.size := by simp [masks,fr,newFrame,out.property]
  refine ⟨by simp [a.size],?_,?_,?_⟩
  · rw [append_buffer _ _ _ _ a.size,List.length_append, List.length_append, a.exactSize,
      pair_count,Nat.sub_zero,length]
  · rw [List.length_append,length,Array.size_push,Nat.succ_mul]
    exact Nat.add_le_add a.allocation size
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · refine ⟨by simp [fr,newFrame],Array.getElem_push_eq,?_,?_⟩
    all_goals rw [show fr.val.pos = ss.size from rfl,offset_push _ _ a.size (Nat.le_refl _),offset_full a.size,← a.exactSize]
    · exact a.allocation
    · rw [List.drop_left]
      exact List.take_of_length_le (Nat.le_of_eq length)
  obtain ⟨idx,row,limit,labels⟩ := a.rows f hf
  have fits := a.row_stop hf idx (Nat.le_refl _)
  rw [offset_full a.size,← a.exactSize] at fits
  refine ⟨by simp;omega,Array.getElem_push_lt idx |>.trans row,?_,?_⟩
  · rwa [offset_push _ _ a.size (Nat.le_of_lt idx)]
  rw [offset_push _ _ a.size (Nat.le_of_lt idx),List.take_drop,List.take_append_of_le_length fits,
    ← List.take_drop,labels]

theorem shrink (h : Aligned d ss os bits (f::stack))
    (earlier : ∀ g ∈ stack, g.val.pos < f.val.pos) :
    Aligned d (ss.shrink f.val.pos) (os.shrink f.val.pos)
      (bits.take (offset ss os f.val.pos)) stack := by
  obtain ⟨pos,_,allocated,_⟩ := h.rows _ List.mem_cons_self
  have len := (labels_after_cut bits h.size (Nat.le_of_lt pos) h.exactSize).1
  refine ⟨by simp [h.size],len,?_,?_⟩
  · rwa [len,Array.size_shrink,Nat.min_eq_left (Nat.le_of_lt pos)]
  intro g hg
  have pre := earlier g hg
  obtain ⟨_,row,left,labels⟩ := h.rows g (List.mem_cons_of_mem f hg)
  have room := h.row_stop (List.mem_cons_of_mem f hg) pre (Nat.le_of_lt pos)
  refine ⟨by rw [Array.size_shrink];omega,?_,?_,?_⟩
  · rwa [Array.getElem_shrink]
  · rwa [offset_shrink _ _ (Nat.le_of_lt pre)]
  rw [offset_shrink _ _ (Nat.le_of_lt pre),List.take_drop,List.take_take,
    Nat.min_eq_left room,← List.take_drop, labels]

theorem advance (h : Aligned d ss os bits (f::stack)) :
    Aligned d ss os bits (Loop.advance f::stack) := by
  refine {h with rows := ?_}
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h.rows f List.mem_cons_self
  exact h.rows _ (List.mem_cons_of_mem _ hg)

theorem tail (h : Aligned d ss os bits (f::stack)) : Aligned d ss os bits stack :=
  {h with rows := fun g hg => h.rows g (List.mem_cons_of_mem _ hg)}

end Aligned
end GenericLasso.Interned.Loop
