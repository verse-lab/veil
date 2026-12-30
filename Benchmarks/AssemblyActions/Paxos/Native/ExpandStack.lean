module

public import ExpandMemory
public import Kraken.Stack
import all Kraken.Separation

@[expose] public section

namespace PaxosNative.Input
open GenericLace.Native Std.ExtHashMap Kraken.Stack

/-- All six local words are callee-save register spills. The routine is
a leaf and no additional stack space is needed during any of its loops. -/
def spills (p a b c d e f : W) :=
  wordAt p a ⋆ (wordAt (p+8) b ⋆ (wordAt (p+16) c ⋆
    (wordAt (p+24) d ⋆ (wordAt (p+32) e ⋆ wordAt (p+40) f))))

def saved (m : Mem 64) (p a b c d e f : W) :=
  write (write (write (write (write (write m p a) (p+8) b) (p+16) c)
    (p+24) d) (p+32) e) (p+40) f

def free (p : W) :=
  Owned 8 p ⋆ (Owned 8 (p+8) ⋆ (Owned 8 (p+16) ⋆
    (Owned 8 (p+24) ⋆ (Owned 8 (p+32) ⋆ Owned 8 (p+40)))))

theorem free_eq (p : W) : Owned 48 p = free p := by
  rw [Owned.split 8 40 _ (by decide), Owned.split 8 32 _ (by decide),
    Owned.split 8 24 _ (by decide), Owned.split 8 16 _ (by decide), Owned.split 8 8 _ (by decide)]
  simp [free, BitVec.add_assoc]

abbrev Local (p : W) (m : Mem 64) : Prop :=
  ∃ (bs : List UInt8) (F : Heap), bs.length = 8 ∧ (Eq (bs.At p) ⋆ F) m

private theorem store {p : W} {m : Mem 64} {R : Heap}
    (x : W) (h : (Owned 8 p ⋆ R) m) :
    Local p m ∧ (wordAt p x ⋆ R) (write m p x) := by
  obtain ⟨bs,len,src⟩ := Owned.elim h
  exact ⟨⟨bs,_,len,src⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨src,len⟩ x.toInt⟩

variable {p a b c d e f : W} {m : Mem 64} {R : Heap}

theorem save (a b c d e f : W) (h : (Owned 48 p ⋆ R) m) :
    let m₁ := write m p a
    let m₂ := write m₁ (p+8) b
    let m₃ := write m₂ (p+16) c
    let m₄ := write m₃ (p+24) d
    let m₅ := write m₄ (p+32) e
    Local p m ∧ Local (p+8) m₁ ∧ Local (p+16) m₂ ∧ Local (p+24) m₃ ∧
      Local (p+32) m₄ ∧ Local (p+40) m₅ ∧ (spills p a b c d e f ⋆ R) (saved m p a b c d e f) := by
  simp only [free_eq, free, sep_assoc] at h
  obtain ⟨s₀, h⟩ := store a h
  rw [sep_comm_l] at h
  obtain ⟨s₁, h⟩ := store b h
  repeat rw [sep_comm_l _ (Owned 8 (p+16))] at h
  obtain ⟨s₂, h⟩ := store c h
  repeat rw [sep_comm_l _ (Owned 8 (p+24))] at h
  obtain ⟨s₃, h⟩ := store d h
  repeat rw [sep_comm_l _ (Owned 8 (p+32))] at h
  obtain ⟨s₄, h⟩ := store e h
  repeat rw [sep_comm_l _ (Owned 8 (p+40))] at h
  obtain ⟨s₅, h⟩ := store f h
  refine ⟨s₀,s₁,s₂,s₃,s₄,s₅,?_⟩
  simpa only [spills, saved, sep_assoc, sep_comm, sep_comm_l] using h

private theorem forget (p v : W) : ∀ m, wordAt p v m → Owned 8 p m :=
  fun _ h => ⟨_, Int.toBytes_length _ _, h⟩

theorem restore (h : (spills p a b c d e f ⋆ R) m) :
    Cell p a m ∧ Cell (p+8) b m ∧ Cell (p+16) c m ∧ Cell (p+24) d m ∧
    Cell (p+32) e m ∧ Cell (p+40) f m ∧ (Owned 48 p ⋆ R) m := by
  have final : (Owned 48 p ⋆ R) m := by
    rw [free_eq]
    exact sep_mono (fun _ => sep_mono (forget _ _) (fun _ => sep_mono (forget _ _)
      (fun _ => sep_mono (forget _ _) (fun _ => sep_mono (forget _ _) (fun _ =>
        sep_mono (forget _ _) (forget _ _)))))) (fun _ x => x) h
  simp only [spills, sep_assoc] at h
  refine ⟨⟨_,h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_,h⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+16) _)] at h
  refine ⟨⟨_,h⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+24) _)] at h
  refine ⟨⟨_,h⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+32) _)] at h
  refine ⟨⟨_,h⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+40) _)] at h
  exact ⟨⟨_,h⟩,final⟩

end PaxosNative.Input
