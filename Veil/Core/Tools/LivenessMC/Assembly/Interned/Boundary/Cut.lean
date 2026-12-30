module

public import Slices
public import Component
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Std.ExtHashMap Stack Scan Slices

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ]

/-- At SCC retirement the root's saved allocation cursors split the
global row buffers at its live position. The current cursors denote
the first free slots of those same buffers. -/
structure Cut (c : Component σ) where
  edges : W
  labels : W
  bits : List W
  aligned : bits.length = (buffer c.retained.liveSuccs c.retained.liveOpts 0).length
  savedEdges : c.saved.edges =
    endAt edges (offset c.retained.liveSuccs c.retained.liveOpts c.step.pos) 16
  savedLabels : c.saved.marks =
    endAt labels (offset c.retained.liveSuccs c.retained.liveOpts c.step.pos) 8
  currentEdges : c.current.edges = endAt edges bits.length 16
  currentLabels : c.current.marks = endAt labels bits.length 8

namespace Cut

variable {c : Component σ} (b : Cut c)

def count (_ : Cut c) := offset c.retained.liveSuccs c.retained.liveOpts c.step.pos

def kept : Mem 64 → Prop :=
  memory c.l.ptr b.edges b.labels (c.retained.liveSuccs.shrink c.step.pos)
    (c.retained.liveOpts.shrink c.step.pos) (b.bits.take b.count)

def released : Mem 64 → Prop :=
  packed c.l.ptr c.saved.edges c.slice ⋆ wordsAt c.saved.marks (b.bits.drop b.count)

def remainder (R : Mem 64 → Prop) : Mem 64 → Prop :=
  b.kept ⋆ (wordsAt c.saved.marks (b.bits.drop b.count) ⋆ R)

def data (cs : CompiledSpec σ L) (cr : Nat) (spec value : W) (R : Mem 64 → Prop) :=
  c.property cs cr spec value ⋆
    (wordAt (c.pass+120) (.ofNat 64 cs.numOptions) ⋆
    (wordAt (c.pass+144) (.ofNat 64 ((1 <<< cs.numOptions) - 1)) ⋆
    (memory c.l.ptr b.edges b.labels c.retained.liveSuccs c.retained.liveOpts b.bits ⋆ R)))

variable {n : Nat}

private theorem sizes (v : c.Valid n) :
    c.retained.liveOpts.size = c.retained.liveSuccs.size ∧
    c.step.pos ≤ c.retained.liveSuccs.size := by
  refine ⟨v.valid.opts.trans v.valid.succs.symm, ?_⟩
  have size : c.retained.liveSuccs.size = c.a.live.size := v.valid.succs
  exact size.symm ▸ Nat.le_of_lt v.pos

include b in
/-- Subtracting the address in the saved frame from the first free
edge pointer measures precisely the suffix that Lasso will scan. -/
theorem ends (v : c.Valid n) :
    c.current.edges = c.saved.edges + .ofNat 64 (c.slice.length * 16) ∧
    c.current.marks = c.saved.marks + .ofNat 64 (c.slice.length * 8) := by
  obtain ⟨eq, bound⟩ := sizes v
  rw [b.currentEdges, b.currentLabels, b.savedEdges, b.savedLabels, b.aligned,
    end_split b.edges 16 eq bound, end_split b.labels 8 eq bound]
  simp only [Component.slice, endAt, BitVec.ofNat_mul]
  exact ⟨rfl, rfl⟩

/-- All released labels and option bits are accounted for. The arrays
on the surviving side have exactly the shape expected after a pop. -/
theorem split (v : c.Valid n) :
    memory c.l.ptr b.edges b.labels c.retained.liveSuccs c.retained.liveOpts b.bits =
      b.kept ⋆ b.released ∧
    (b.bits.take b.count).length = b.count ∧ (b.bits.drop b.count).length = c.slice.length := by
  obtain ⟨eq, bound⟩ := sizes v
  refine ⟨?_, labels_after_cut b.bits eq bound b.aligned⟩
  rw [released, b.savedEdges, b.savedLabels]
  exact cut _ _ _ _ eq bound b.aligned

variable (cs : CompiledSpec σ L) (cr : Nat) (spec value : W) (R : Mem 64 → Prop)

/-- Expose the exact scan inputs required by linked_finish, leaving
the full prefix and every label in its separation frame. -/
theorem scan (v : c.Valid cs.numMarks) :
    b.data cs cr spec value R = c.scanData cs cr spec value (b.remainder R) := by
  rw [data, (b.split v).1, released, Component.scanData, inputsAt, remainder]
  ac_rfl

/-- Reassemble the global buffers after scanning. All three continuations
of linked_finish carry these same words, including the updated selection. -/
theorem join (v : c.Valid cs.numMarks) :
    c.scanData cs cr spec value (c.fields cs.numMarks (b.remainder R)) =
      c.fields cs.numMarks (b.data cs cr spec value R) := by
  rw [b.scan cs cr spec value R v]
  unfold Component.scanData Component.fields
  ac_rfl

end Cut
end GenericLasso.Interned.Boundary
