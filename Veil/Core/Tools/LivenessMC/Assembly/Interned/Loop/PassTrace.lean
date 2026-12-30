module

public import Counts
public import Pass
public import ParentMemory
public import Stem
public import RootList
public import ExpansionMemory
import all Counts
import all Pass
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.LiveStack

/-! A logical state at the head of the assembly loop. The model's expansion
function can change its own state (for example an intern table) at every call.
The ghost graph in `History` is filled on demand, only for the rows fetched
so far. An unknown vertex has no obligations about unobserved edges. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary

abbrev Row (σ : Type u) := Array σ × Array (Std.HashSet Nat) × Array Nat
abbrev Frames (σ : Type u) := List (Frame σ Nat)

variable {σ : Type u} {L : Type w} {μ : Type x}

/-- Finite storage limits for a pass. These are bounds, not precomputed rows. -/
structure Space (σ : Type u) where
  keys : List σ
  degree : Nat
  unique : keys.Nodup
  limit : Nat
  room : keys.length ≤ limit
  vertices : (limit + 1) * 80 < 2^64
  edges : (limit + 1) * degree < 2^60



structure Legal (d : Space σ) (cs : CompiledSpec σ L) (r : Row σ) : Prop where
  closed : ∀ q ∈ r.1, q ∈ d.keys
  size : r.1.size ≤ d.degree
  marks : ∀ m ∈ r.2.1, marksToBitmask m < 2^64
  options : ∀ b ∈ r.2.2, b < 2^(cs.numOptions + cs.numOptMarks)

/-- A frame, the corresponding pair on the auxiliary stack, and the
unconsumed parent frames. The first root always lives at position zero. -/
inductive Matched (d : Space σ) (cs : CompiledSpec σ L) :
    Array (Nat × Nat) → Frames σ → Prop where
  | empty : Matched d cs #[] []
  | push {ds rest low mask} {f : Frame σ Nat} (tail : Matched d cs ds rest)
      (row : Legal d cs (f.val.succ, f.val.succMarks, f.val.succOpts))
      (idx : f.val.idx ≤ f.val.succ.size) (acc : f.val.acc < 2^64)
      (pos : low ≤ f.val.pos) (bits : mask < 2^64)
      (root : rest = [] → f.val.pos = 0) :
      Matched d cs (ds.push (low,mask)) (f :: rest)

variable {d : Space σ} {cs : CompiledSpec σ L}
    {ds : Array (Nat × Nat)} {stack : Frames σ} {f : Frame σ Nat}

theorem Matched.depth (h : Matched d cs ds stack) : ds.size = stack.length := by
  induction h with
  | empty => rfl
  | push _ _ _ _ _ _ _ ih => rw [Array.size_push, List.length_cons, ih]

theorem Matched.head (h : Matched d cs ds (f :: stack)) :
    ∃ low mask, ds.back? = some (low,mask) ∧ Matched d cs ds.pop stack ∧
      Legal d cs (f.val.succ, f.val.succMarks, f.val.succOpts) ∧
      f.val.idx ≤ f.val.succ.size ∧ f.val.acc < 2^64 ∧ low ≤ f.val.pos ∧
      mask < 2^64 ∧ (stack = [] → f.val.pos = 0) := by
  cases h with
  | push tail row idx acc pos bits root =>
    exact ⟨_,_, by simp, by rwa [Array.pop_push], row, idx, acc, pos, bits, root⟩

def advance (f : Frame σ Nat) : Frame σ Nat :=
  ⟨{f.val with idx := f.val.idx + 1},f.property⟩

theorem Matched.advance (h : Matched d cs ds (f :: stack)) (idx : f.val.idx < f.val.succ.size) :
    Matched d cs ds (Loop.advance f :: stack) := by
  cases h with
  | push tail row _ acc pos bits root => exact .push tail row idx acc pos bits root

theorem Matched.replace (h : Matched d cs ds (f :: stack))
    {low mask : Nat} (top : ds.back? = some (low,mask)) (l k : W) (down : l.toNat ≤ low) :
    Matched d cs (ds.pop.push (l.toNat,k.toNat)) (f :: stack) := by
  cases h with
  | push tail row idx acc pos bits root =>
    rw [Array.back?_push] at top
    cases top
    rw [Array.pop_push]
    exact .push tail row idx acc (Nat.le_trans down pos) (BitVec.isLt _) root

variable [BEq σ] [Hashable σ] [Inhabited σ]

def graph (rows : σ → Row σ) (q : σ) := (rows q).1

/-- Only the option bits and targets of live vertices are retained. The
model need not agree with an earlier query at any unexpanded state. -/
structure History (d : Space σ) (cs : CompiledSpec σ L) (a : StreettAuxF σ)
    (stack : Frames σ) : Prop where
  observed : ∃ rows : σ → Row σ, (∀ q, Legal d cs (rows q)) ∧
    InvF (graph rows) rows (stack.map (·.val)) a
  shape : Matched d cs a.dstack stack
  cover : a.live.toList ⊆ d.keys
  empty : stack = [] → a.live.size = 0
  searching : a.witness.size = 0
  disjoint : ∀ i (hi : i < a.live.size), a.live[i] ∉ a.dead
  budget : a.live.size + a.dead.size + Pass.remaining d.keys a ≤ d.keys.length

namespace History

variable {a : StreettAuxF σ}

theorem init (d : Space σ) (cs : CompiledSpec σ L) : History d cs streettInitAuxF [] := by
  refine ⟨⟨fun _ => (#[],#[],#[]), fun _ => ?_, streettInitAuxF_inv _ _⟩, .empty, ?_,
    fun _ => rfl, rfl, ?_, ?_⟩
  · constructor <;> simp
  · simp [streettInitAuxF]
  · simp [streettInitAuxF]
  · simpa only [Pass.remaining, streettInitAuxF, Array.size_empty, Std.HashSet.size_emptyWithCapacity,
      Nat.zero_add] using List.length_filter_le (Pass.fresh
        (Std.HashMap.emptyWithCapacity 0) (Std.HashSet.emptyWithCapacity 0)) d.keys

theorem lookup (h : History d cs a stack) : LiveWF a.live a.liveIndex := by
  obtain ⟨_,_,hv⟩ := h.observed
  exact hv.wf

theorem sizes (h : History d cs a stack) :
    a.liveSuccs.size = a.live.size ∧ a.liveOpts.size = a.live.size := by
  obtain ⟨_,_,hv⟩ := h.observed
  exact ⟨hv.size1,hv.size2⟩

theorem pos (h : History d cs a stack) (hf : f ∈ stack) : f.val.pos < a.live.size := by
  obtain ⟨_,_,hv⟩ := h.observed
  exact (hv.frames _ (List.mem_map_of_mem hf)).1

theorem earlier (h : History d cs a (f::stack)) :
    ∀ g ∈ stack, g.val.pos < f.val.pos := by
  obtain ⟨_,_,hv⟩ := h.observed
  exact fun g hg => (List.pairwise_cons.mp hv.sorted).1 _ (List.mem_map_of_mem hg)

theorem depth (h : History d cs a stack) : stack.length ≤ a.live.size := by
  obtain ⟨_,_,hv⟩ := h.observed
  have bound : ∀ n : Nat, (∀ g ∈ stack, g.val.pos < n) → stack.length ≤ n := by
    have sorted : List.Pairwise (fun f g : Frame σ Nat => g.val.pos < f.val.pos) stack :=
      List.pairwise_map.mp hv.sorted
    clear hv h
    induction stack with
    | nil => simp
    | cons f fs ih =>
      rw [List.pairwise_cons] at sorted
      intro n hn
      exact Nat.le_trans (Nat.succ_le_succ (ih sorted.2 _ sorted.1)) (hn _ List.mem_cons_self)
  exact bound _ fun _ hf => h.pos hf

theorem bump (h : History d cs a (f::stack)) (idx : f.val.idx < f.val.succ.size) :
    History d cs a (advance f::stack) := by
  obtain ⟨rows, valid, inv⟩ := h.observed
  exact ⟨⟨rows,valid,inv.bump _⟩,h.shape.advance idx,h.cover,by simp,h.searching,h.disjoint,h.budget⟩

theorem replace (h : History d cs a (f::stack))
    {low mask : Nat} (top : a.dstack.back? = some (low,mask)) (l k : W) (down : l.toNat ≤ low) :
    History d cs {a with dstack := a.dstack.pop.push (l.toNat,k.toNat)} (f::stack) := by
  obtain ⟨rows, valid, inv⟩ := h.observed
  exact ⟨⟨rows,valid,inv.wf,inv.size1,inv.size2,inv.frames,inv.sorted,inv.retained,inv.witOK⟩,
    h.shape.replace top l k down, h.cover,by simp,h.searching,h.disjoint,h.budget⟩

end History
end GenericLasso.Interned.Loop
