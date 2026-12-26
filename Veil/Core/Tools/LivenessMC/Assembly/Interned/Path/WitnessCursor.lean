module

public import WitnessRestore
import all Kraken.Separation

/-! The two scans of a BFS level. First test each target in queue order,
then append the first discoveries of each outgoing row in queue order.
Expansion never starts if a target was found in the current level. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Std.ExtHashMap

abbrev Region := Mem 64 → Prop

inductive Event | empty | probe | expand | found
def Event.word : Event → W | .empty => 0 | .probe => 1 | .expand => 2 | .found => 3

structure Cursor where
  head : W
  stop : W
  tail : W
  probe : W

namespace Cursor

def atMem (x : Cursor) (c : W) : Region :=
  wordAt c x.head ⋆ (wordAt (c+8) x.stop ⋆ (wordAt (c+16) x.tail ⋆ wordAt (c+24) x.probe))

def start (x : Cursor) : Cursor × Event :=
  if x.head = x.tail then (x,.empty)
  else ({x with stop := x.tail,probe := x.head},.probe)

def after (x : Cursor) (parent tail : W) : Cursor × Event :=
  if parent = 0 then start {x with tail}
  else
    let y := {x with head := parent+16,tail}
    if y.head = x.stop then start y else (y,.expand)

def answer (x : Cursor) (yes : Bool) : Cursor × Event :=
  if yes then (x,.found)
  else if x.probe+16 = x.stop then (x,.expand)
  else ({x with probe := x.probe+16},.probe)

variable {x : Cursor} {c : W} {R : Region} {m : Mem 64}

theorem read (h : (x.atMem c ⋆ R) m) :
    Cell c x.head m ∧ Cell (c+8) x.stop m ∧ Cell (c+16) x.tail m ∧ Cell (c+24) x.probe m := by
  simp only [atMem,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+16) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+24) _)] at h
  exact ⟨_,h⟩

private theorem update {a b : W} (v : W) (h : (wordAt a b ⋆ R) m) :
    (wordAt a v ⋆ R) (write m a v) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ _

theorem setHead (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with head := v} : Cursor).atMem c ⋆ R) (write m c v) := by
  simp only [atMem,sep_assoc] at h ⊢
  exact update v h

theorem setStop (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with stop := v} : Cursor).atMem c ⋆ R) (write m (c+8) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  rw [sep_comm_l] at h ⊢
  exact update v h

theorem setTail (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with tail := v} : Cursor).atMem c ⋆ R) (write m (c+16) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+16) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+16) _)]
  exact update v h

theorem setProbe (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with probe := v} : Cursor).atMem c ⋆ R) (write m (c+24) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+24) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+24) _)]
  exact update v h

end Cursor
end GenericLasso.Interned.Path
