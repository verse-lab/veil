module

public import Driver
public import Kraken.Stack
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Std.ExtHashMap Kraken.Stack

/-- Header fields accessed on both entry and return. -/
def header (pass phase top : W) : Mem 64 → Prop :=
  wordAt (pass + 32) top ⋆ wordAt pass phase

theorem read_header {p phase top : W} {m : Mem 64} {R : Mem 64 → Prop}
    (h : (header p phase top ⋆ R) m) : Cell (p + 32) top m ∧ Cell p phase m := by
  rw [header, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  exact ⟨_, h⟩

theorem write_header {p phase top : W} {m : Mem 64} {R : Mem 64 → Prop}
    (result frame : W) (h : (header p phase top ⋆ R) m) :
    Cell (p + 32) top m ∧ Cell p phase (write m (p + 32) frame) ∧
    (header p result frame ⋆ R) (write (write m (p + 32) frame) p result) := by
  rw [header, sep_assoc] at h
  have first := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ frame.toInt
  rw [sep_comm_l] at first
  refine ⟨⟨_, h⟩, ⟨_, first⟩, ?_⟩
  rw [header, sep_assoc, sep_comm_l]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨first, Int.toBytes_length _ _⟩ result.toInt

/-- The first word below the local frame is the call slot on x86-64.
On AArch64 it is the save slot for x19. Both then save two registers
and leave the last eight bytes as padding. -/
def stack (sp : W) (first : Mem 64 → Prop) (a b : W) : Mem 64 → Prop :=
  first ⋆ (wordAt (sp - 24) a ⋆ (wordAt (sp - 16) b ⋆ Owned 8 (sp - 8)))

abbrev Slot (p : W) (m : Mem 64) : Prop :=
  ∃ (bs : List UInt8) (F : Mem 64 → Prop), bs.length = 8 ∧ (Eq (bs.At p) ⋆ F) m

private theorem reserve_eq (sp : W) :
    Reserve 32 sp = Owned 8 (sp - 32) ⋆ (Owned 8 (sp - 24) ⋆
      (Owned 8 (sp - 16) ⋆ Owned 8 (sp - 8))) := by
  have off (x a b : W) (e : -a + 8 = -b) : x - a + BitVec.ofNat 64 8 = x - b := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    exact congrArg (x + ·) e
  rw [show Reserve 32 sp = Owned (8+24) (sp - 32) by rfl, Owned.split 8 24 _ (by decide)]
  rw [off sp 32 24 rfl, Owned.split 8 16 _ (by decide), off sp 24 16 rfl,
      Owned.split 8 8 _ (by decide), off sp 16 8 rfl]

private theorem save_one {p : W} {m : Mem 64} {R : Mem 64 → Prop}
    (x : W) (h : (Owned 8 p ⋆ R) m) :
    Slot p m ∧ (wordAt p x ⋆ R) (write m p x) := by
  obtain ⟨bs, len, src⟩ := Owned.elim h
  exact ⟨⟨bs, _, len, src⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨src, len⟩ x.toInt⟩

variable {sp : W} {m : Mem 64} {R first : Mem 64 → Prop}

private theorem save_last (a b : W)
    (h : (first ⋆ (Owned 8 (sp - 24) ⋆ (Owned 8 (sp - 16) ⋆ (Owned 8 (sp - 8) ⋆ R)))) m) :
    Slot (sp - 24) m ∧ Slot (sp - 16) (write m (sp - 24) a) ∧
    (stack sp first a b ⋆ R) (write (write m (sp - 24) a) (sp - 16) b) := by
  rw [sep_comm_l] at h
  obtain ⟨src, h⟩ := save_one a h
  rw [sep_comm_l _ (Owned 8 (sp - 16)), sep_comm_l _ (Owned 8 (sp - 16))] at h
  obtain ⟨dst, h⟩ := save_one b h
  refine ⟨src, dst, ?_⟩
  rw [stack, sep_assoc, sep_assoc, sep_assoc, sep_comm_l,
      sep_comm_l _ (wordAt _ b), sep_comm_l _ (wordAt _ b)]
  exact h

theorem save_two (a b : W) (h : (Reserve 32 sp ⋆ R) m) :
    Slot (sp - 24) m ∧ Slot (sp - 16) (write m (sp - 24) a) ∧
    (stack sp (Owned 8 (sp - 32)) a b ⋆ R)
      (write (write m (sp - 24) a) (sp - 16) b) := by
  rw [reserve_eq, sep_assoc, sep_assoc, sep_assoc] at h
  exact save_last a b h

theorem save_three (x a b : W) (h : (Reserve 32 sp ⋆ R) m) :
    Slot (sp - 32) m ∧ Slot (sp - 24) (write m (sp - 32) x) ∧
    Slot (sp - 16) (write (write m (sp - 32) x) (sp - 24) a) ∧
    (stack sp (wordAt (sp - 32) x) a b ⋆ R)
      (write (write (write m (sp - 32) x) (sp - 24) a) (sp - 16) b) := by
  rw [reserve_eq, sep_assoc, sep_assoc, sep_assoc] at h
  obtain ⟨slot, h⟩ := save_one x h
  exact ⟨slot, save_last a b h⟩

private theorem forget_word (p v : W) : ∀ m, wordAt p v m → Owned 8 p m :=
  fun _ h => ⟨_, Int.toBytes_length _ _, h⟩

theorem restore {a b : W} (h : (stack sp first a b ⋆ R) m)
    (free : ∀ m, first m → Owned 8 (sp - 32) m) :
    Cell (sp - 24) a m ∧ Cell (sp - 16) b m ∧ (Reserve 32 sp ⋆ R) m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stack, sep_assoc, sep_assoc, sep_assoc, sep_comm_l] at h
    exact ⟨_, h⟩
  · rw [stack, sep_assoc, sep_assoc, sep_assoc, sep_comm_l _ (wordAt _ b),
        sep_comm_l _ (wordAt _ b)] at h
    exact ⟨_, h⟩
  · rw [reserve_eq]
    exact sep_mono (fun _ => sep_mono free (fun _ => sep_mono (forget_word _ _)
      (fun _ => sep_mono (forget_word _ _) (fun _ x => x)))) (fun _ x => x) h

theorem restore_three {x a b : W} (h : (stack sp (wordAt (sp - 32) x) a b ⋆ R) m) :
    Cell (sp - 32) x m ∧ Cell (sp - 24) a m ∧ Cell (sp - 16) b m ∧ (Reserve 32 sp ⋆ R) m := by
  refine ⟨?_, restore h (forget_word _ _)⟩
  rw [stack, sep_assoc] at h
  exact ⟨_, h⟩

end GenericLasso.Interned.Boundary
