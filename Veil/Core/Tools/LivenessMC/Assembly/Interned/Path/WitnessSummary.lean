module

public import WitnessShape
import all Kraken.Separation

/-! Three consecutive words accumulate the acceptance and fairness
information needed by the report. The roots and successor arrays can
be inspected from the rest of the caller's memory. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate.Summary
open GenericLace.Native Std.ExtHashMap

def atMem (x : Summary) (p : W) : Region :=
  wordAt p x.property ⋆ (wordAt (p+8) x.alive ⋆ wordAt (p+16) x.seen)

variable {x : Summary} {p : W} {R : Region} {m : Mem 64}

theorem read (h : (x.atMem p ⋆ R) m) :
    Cell p x.property m ∧ Cell (p+8) x.alive m ∧ Cell (p+16) x.seen m := by
  simp only [atMem,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (p+16) _)] at h
  exact ⟨_,h⟩

private theorem update {a b : W} (v : W) (h : (wordAt a b ⋆ R) m) :
    (wordAt a v ⋆ R) (write m a v) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ _

theorem setProperty (v : W) (h : (x.atMem p ⋆ R) m) :
    (({x with property := v} : Summary).atMem p ⋆ R) (write m p v) := by
  simp only [atMem,sep_assoc] at h ⊢
  exact update v h

theorem setAlive (v : W) (h : (x.atMem p ⋆ R) m) :
    (({x with alive := v} : Summary).atMem p ⋆ R) (write m (p+8) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  rw [sep_comm_l] at h ⊢
  exact update v h

theorem setSeen (v : W) (h : (x.atMem p ⋆ R) m) :
    (({x with seen := v} : Summary).atMem p ⋆ R) (write m (p+16) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (p+16) _)] at h
  repeat rw [sep_comm_l _ (wordAt (p+16) _)]
  exact update v h

end GenericLasso.Interned.Path.Validate.Summary
