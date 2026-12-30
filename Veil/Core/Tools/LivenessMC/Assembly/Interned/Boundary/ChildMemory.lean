module

public import StartMemory
public import Header
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Lasso.InternNat Std.ExtHashMap Stack Push

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] [Inhabited σ]
  [LawfulBEq σ] [LawfulHashable σ]

/-- A DFS frame about to visit an outgoing edge. Its target and marks
are taken directly from the parent, including the edge index. -/
structure Child (σ : Type u) (L : Type w) [BEq σ] [Hashable σ] where
  arena : Start σ
  cs : CompiledSpec σ L
  committed : Nat
  parent : Frame σ Nat
  index : parent.val.idx < parent.val.succ.size
  low : Nat
  mask : Nat
  edges : W
  labels : W

namespace Child

variable (b : Child σ L)

def target := b.parent.val.succ[b.parent.val.idx]'b.index

def marks := b.parent.val.succMarks[b.parent.val.idx]'(by rw [b.parent.property]; exact b.index)

def bits := BitVec.ofNat 64 (marksToBitmask b.marks)

def addr := endAt b.arena.l.dfs (b.arena.aux.dstack.size - 1) 80

def input : Dispatch.Input :=
  Dispatch.input b.cs b.committed b.arena.aux b.parent b.low b.mask
    (b.addr + 16) b.edges (b.arena.l.ptr b.target)

def result : W := if b.arena.room then 1 else 4

structure Valid : Prop where
  valid : b.arena.Valid
  inside : b.target ∈ b.arena.domain
  fresh : liveStatusOfP b.arena.aux.liveIndex b.arena.aux.dead b.target = .unknown
  top : b.arena.aux.dstack.back? = some (b.low, b.mask)
  size : b.parent.val.succ.size < 2 ^ 60
  low : b.low < 2 ^ 64
  pos : b.parent.val.pos < 2 ^ 64
  mask : b.mask < 2 ^ 64
  numMarks : b.cs.numMarks < 64
  labels : marksToBitmask b.marks < 2 ^ 64

/-- The parent owns the selected edge and its label. Its lowlink and
mask belong to the DFS stack, and the target word to the status table. -/
def parentAt (idx : W) : Mem 64 → Prop :=
  let i := b.input
  wordAt (b.addr+16) idx ⋆ (wordAt (b.addr+16+8) i.size ⋆
    (wordAt (b.edges + (i.idx <<< 4)) (b.arena.l.ptr b.target) ⋆
    (wordAt (b.addr+32) b.edges ⋆ (wordAt (b.addr+64) i.pos ⋆
    (wordAt (b.arena.pass+104) i.full ⋆ (wordAt (b.addr+40) b.labels ⋆
      wordAt (b.labels + (i.idx <<< 3)) b.bits))))))

def before (R : Mem 64 → Prop) := b.arena.request (b.parentAt b.input.idx ⋆ R)

def after (R : Mem 64 → Prop) :=
  b.arena.inserted b.target b.marks (b.parentAt b.input.next ⋆ R)

theorem fresh (h : b.Valid) :
    Dispatch.status b.cs b.committed b.arena.aux b.parent = .unknown := by
  rw [Dispatch.status, dite_eq_left b.index]
  exact h.fresh

theorem action (h : b.Valid) :
    Dispatch.select b.cs b.committed b.arena.aux b.parent b.low b.mask =
      .push b.target b.marks := by
  rw [Dispatch.select, dite_eq_left b.index]
  simp only [b.fresh h]
  rfl

omit [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ] in
theorem adjacent (h : b.Valid) : b.addr + 80 = b.arena.frame := by
  obtain ⟨ds, eq⟩ := Array.back?_eq_some_iff.mp h.top
  rw [h.valid.frame, addr, eq, Array.size_push, Nat.add_sub_cancel, endAt, endAt, BitVec.ofNat_add,
    BitVec.add_mul, ← BitVec.add_assoc]
  simp

/-- Expose the current target word and top lowlink and mask just for
dispatch. The same separation frame works before and after the cursor
increment, so the subsequent push regains the complete status table. -/
theorem split (h : b.Valid) (R : Mem 64 → Prop) :
    ∃ F, ∀ idx, b.arena.request (b.parentAt idx ⋆ R) =
      b.input.memory idx ⋆ (b.input.header b.addr b.arena.pass b.labels b.bits ⋆ F) := by
  have tag : status b.arena.aux.liveIndex b.arena.aux.dead b.target = 0 := by
    rw [status_code, h.fresh]
  obtain ⟨F, eq, _⟩ := Stack.focus (f := status b.arena.aux.liveIndex b.arena.aux.dead)
    (g := status b.arena.aux.liveIndex b.arena.aux.dead) h.valid.nd h.inside b.arena.l.ptr
    (fun _ _ => rfl)
  rw [tag] at eq
  obtain ⟨ds, top⟩ := Array.back?_eq_some_iff.mp h.top
  have frames : dfsAt b.arena.l.dfs b.arena.aux.dstack.toList =
      dfsAt b.arena.l.dfs ds.toList ⋆
        dfsSlot b.addr (.ofNat 64 b.low) (.ofNat 64 b.mask) := by
    rw [addr, top, Array.toList_push, dfs_push, Array.size_push, Nat.add_sub_cancel,
      Array.length_toList]
  have next : b.input.idx ≠ b.input.size := by
    have le := b.index
    have lt := h.size
    change BitVec.ofNat 64 b.parent.val.idx ≠ BitVec.ofNat 64 b.parent.val.succ.size
    simp [← BitVec.toNat_inj]
    omega
  refine ⟨liveAt b.arena.l b.arena.l.live (rows b.arena.aux) ⋆
    (dfsAt b.arena.l.dfs ds.toList ⋆ (F ⋆ (b.arena.spareAt ⋆ R))), ?_⟩
  intro idx
  simp only [Start.request, stackAt, frames, eq, parentAt, Dispatch.Input.memory,
    Dispatch.Input.header, ite_eq_right next, dfsSlot]
  simp only [input, Dispatch.input, b.fresh h, Dispatch.tag, BitVec.add_assoc,
    show (16 : W) + 8 = 24 by rfl]
  ac_rfl

end Child
end GenericLasso.Interned.Boundary
