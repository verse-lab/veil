module

public import PassArena
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP

@[expose] public section
namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Std.ExtHashMap

variable {σ : Type u} {L : Type w} {μ : Type x} [BEq σ] [Hashable σ] [Inhabited σ]
    {a : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ} {bits : List W}
    {d : Space σ} {cs : CompiledSpec σ L}

theorem Invariant.sizes (h : Invariant d cs a fs bits) :
    a.live.size < 2^63 ∧ a.live.size * 24 < 2^64 ∧ fs.length < d.limit + 1 := by
  have := h.history.budget
  have := h.history.depth
  have := d.room
  have := d.vertices
  omega

omit [BEq σ] [Hashable σ] [Inhabited σ] in
theorem Legal.size_lt {out : Row σ} (h : Legal d cs out) : out.1.size < 2^60 := by
  have bound : d.degree ≤ (d.limit+1) * d.degree :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact Nat.lt_of_le_of_lt (Nat.le_trans h.size bound) d.edges

theorem Invariant.ranges (h : Invariant d cs a (f::fs) bits) :
    f.val.pos < 2^63 ∧ bits.length < 2^60 :=
  ⟨Nat.lt_trans (h.history.pos List.mem_cons_self) h.sizes.1,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h.extent) d.edges⟩

theorem Invariant.back (h : Invariant d cs a (f::fs) bits) :
    ∃ low mask, a.dstack.back? = some (low,mask) ∧ low < 2^63 ∧ mask < 2^64 ∧
      Legal d cs (f.val.succ,f.val.succMarks,f.val.succOpts) ∧
      f.val.idx ≤ f.val.succ.size ∧ f.val.acc < 2^64 ∧
      (low ≠ f.val.pos → fs ≠ []) := by
  obtain ⟨low,mask,top,_,legal,idx,acc,pos,lim,root⟩ := h.history.shape.head
  refine ⟨low,mask,top,Nat.lt_of_le_of_lt pos h.ranges.1,lim,legal,idx,acc,?_⟩
  intro ne end'
  have := root end'
  omega

theorem Invariant.labels (h : Invariant d cs a (f::fs) bits) :
    let b := Recorded.materialize a (f::fs)
    (bits.drop (Parent.atRow b f)).take f.val.succ.size = masks f := by
  obtain ⟨_,_,_,labels⟩ := h.aligned.rows f List.mem_cons_self
  exact labels

variable [LawfulBEq σ] [LawfulHashable σ]
namespace Arena

variable (c : Arena σ L)

abbrev tree (expand : μ → σ → Expansion σ × μ) :=
  dfsGoM (streettOpsP c.cs c.committed) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0)
    expand

abbrev roots (expand : μ → σ → Expansion σ × μ) :=
  genericDFSGoM (streettOpsP c.cs c.committed) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0)
    expand

/-- At the root cursor, the continuation immediately enters `genericDFSGoM`.
At the dispatch cursor it first finishes the current DFS tree. -/
def run (expand : μ → σ → Expansion σ × μ) (roots : List σ) (m : μ)
    (a : StreettAuxF σ) (fs : Frames σ) :=
  match c.tree expand m a fs with
  | some (none,b,u) => c.roots expand roots u b
  | answer => answer

theorem run_nil (expand : μ → σ → Expansion σ × μ) (roots : List σ) (m : μ)
    (a : StreettAuxF σ) : c.run expand roots m a [] = c.roots expand roots m a := by
  rw [run,tree,dfsGoM.eq_def]

theorem step (expand : μ → σ → Expansion σ × μ) (roots : List σ) (m : μ)
    {a b : StreettAuxF σ} {fs gs : Frames σ} (eq : c.tree expand m a fs = c.tree expand m b gs) :
    c.run expand roots m a fs = c.run expand roots m b gs := by
  rw [run,eq,run]

def cursorFrame (fs : Frames σ) : W := c.frame (fs.length-1)
def cursor (fs : Frames σ) (root dispatch : Nat) : Nat := if fs.isEmpty then root else dispatch

end Arena
end GenericLasso.Interned.Loop
