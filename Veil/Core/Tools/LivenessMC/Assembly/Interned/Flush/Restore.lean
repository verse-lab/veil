module

public import Flush
import all Kraken.Separation

/-!
The live suffix stays in memory after a flush. The found path leaves its
end unchanged for witness reconstruction. The ordinary path first rewinds
the end, then restores allocation cursors from the root of the closed SCC.
-/

@[expose] public section

namespace GenericLasso.Interned.Flush
open GenericLace.Native Lasso Std.ExtHashMap GenericLasso.Interned.Stack

variable {σ : Type u} [BEq σ] [Hashable σ]

def liveBefore (l : Layout σ) (domain : List σ) (aux : StreettAuxF σ) : Mem 64 → Prop :=
  region l domain (rows aux) aux.liveIndex aux.dead

def liveAfter (l : Layout σ) (domain : List σ) (aux : StreettAuxF σ) (pos : Nat) :
    Mem 64 → Prop :=
  let out := liveFlush aux.live aux.liveIndex aux.dead pos
  region l domain (remaining aux pos) out.2.1 out.2.2 ⋆
    liveAt l (endAt l.live pos 24) ((rows aux).drop pos)

def limits (pass frame next stop : W) : Mem 64 → Prop :=
  wordAt (pass+48) next ⋆ wordAt (frame+48) stop

variable {pass frame next stop base : W} {m : Mem 64} {R : Mem 64 → Prop}

theorem limits.read (h : (limits pass frame next stop ⋆ R) m) :
    Cell (pass+48) next m ∧ Cell (frame+48) stop m := by
  rw [limits, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  exact ⟨_, h⟩

theorem limits.rewind (h : (limits pass frame next stop ⋆ R) m) :
    (limits pass frame stop stop ⋆ R) (write m (pass+48) stop) := by
  rw [limits, sep_assoc] at h ⊢
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _

/-- An expansion owns one cursor into the packed edge buffer, a second
into the edge-mark buffer, and the number of unallocated slots. -/
structure Cursors where
  edges : W
  marks : W
  capacity : W

def copyAt (dst src old value : W) : Mem 64 → Prop :=
  wordAt dst old ⋆ wordAt src value

/-- The pass record holds the current values and the frame holds their
saved values. The base pointer distinguishes a root from a child. -/
def cursorsAt (pass frame base count pos : W) (current saved : Cursors) : Mem 64 → Prop :=
  copyAt (pass+64) (frame+64) count pos ⋆
    (copyAt (pass+72) (frame+32) current.edges saved.edges ⋆
      (copyAt (pass+80) (frame+40) current.marks saved.marks ⋆
        (copyAt (pass+88) (frame+72) current.capacity saved.capacity ⋆ wordAt (pass+24) base)))

private theorem copy {dst src old value : W}
    (h : (copyAt dst src old value ⋆ R) m) :
    Cell src value m ∧ Cell dst old m ∧
      (copyAt dst src value value ⋆ R) (write m dst value) := by
  rw [copyAt, sep_assoc] at h
  rw [copyAt, sep_assoc]
  refine ⟨?_, ⟨_, h⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _⟩
  rw [sep_comm_l] at h
  exact ⟨_, h⟩

def restore (m : Mem 64) (pass pos : W) (saved : Cursors) : Mem 64 :=
  write (write (write (write m (pass+64) pos)
    (pass+72) saved.edges) (pass+80) saved.marks) (pass+88) saved.capacity

theorem cursorsAt.restore {count pos : W} {current saved : Cursors}
    (h : (cursorsAt pass frame base count pos current saved ⋆ R) m) :
    let m1 := write m (pass+64) pos
    let m2 := write m1 (pass+72) saved.edges
    let m3 := write m2 (pass+80) saved.marks
    let m4 := restore m pass pos saved
    Cell (frame+64) pos m ∧ Cell (pass+64) count m ∧
    Cell (frame+32) saved.edges m1 ∧ Cell (pass+72) current.edges m1 ∧
    Cell (frame+40) saved.marks m2 ∧ Cell (pass+80) current.marks m2 ∧
    Cell (frame+72) saved.capacity m3 ∧ Cell (pass+88) current.capacity m3 ∧
    Cell (pass+24) base m4 ∧ (cursorsAt pass frame base pos pos saved saved ⋆ R) m4 := by
  rw [cursorsAt, sep_assoc] at h
  obtain ⟨a, a', h⟩ := copy h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨b, b', h⟩ := copy h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨c, c', h⟩ := copy h
  rw [sep_comm_l, sep_assoc] at h
  obtain ⟨d, d', h⟩ := copy h
  rw [sep_comm_l] at h
  refine ⟨a, a', b, b', c, c', d, d', ⟨_, h⟩, ?_⟩
  rw [cursorsAt, sep_assoc, sep_comm_l, sep_assoc, sep_comm_l, sep_assoc,
    sep_comm_l, sep_assoc, sep_comm_l]
  exact h

end GenericLasso.Interned.Flush
