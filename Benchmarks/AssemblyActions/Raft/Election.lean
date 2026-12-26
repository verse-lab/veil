module

public import Append
import all Kraken.Separation

/-! Compact in-place representation of a candidate and the replication
rows created by a successful election. -/

@[expose] public section

namespace RaftElection
open GenericLace.Native Std.ExtHashMap

structure Data where
  role : W
  term : W
  first : W
  second : W

def elected (x : Data) : Data := ⟨2, x.term, x.second+1, 0⟩

def elect (x : Data) (servers : W) : W × Data :=
  if x.role = 1 ∧ servers >>> 1 < x.first then (1, elected x) else (0, x)

def record (p : W) (x : Data) : Mem 64 → Prop :=
  wordAt (p+16) x.first ⋆ (wordAt (p+24) x.second ⋆ (wordAt p x.role ⋆ wordAt (p+8) x.term))

theorem stores {p : W} {x : Data} {m : Mem 64} {R : Mem 64 → Prop}
    (mem : (record p x ⋆ R) m) :
    let m1 := write m (p+16) (x.second+1)
    let m2 := write m1 (p+24) 0
    Cell p x.role m ∧ Cell (p+16) x.first m ∧ Cell (p+24) x.second m ∧
    Cell (p+24) x.second m1 ∧ Cell p x.role m2 ∧
    (record p (elected x) ⋆ R) (write m2 p 2) := by
  simp only [record, sep_assoc] at mem
  have role : Cell p x.role m := by
    rw [sep_comm_l _ (wordAt p _), sep_comm_l] at mem
    exact ⟨_, mem⟩
  have second : Cell (p+24) x.second m := by
    rw [sep_comm_l] at mem
    exact ⟨_, mem⟩
  have a := Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ (x.second+1).toInt
  rw [sep_comm_l] at a
  have b := Mem.storeInt_sep _ 8 _ _ _ ⟨a, Int.toBytes_length _ _⟩ (0 : W).toInt
  rw [sep_comm_l _ (wordAt p _), sep_comm_l] at b
  refine ⟨role, ⟨_, mem⟩, second, ⟨_, a⟩, ⟨_, b⟩, ?_⟩
  simp only [record, elected, sep_assoc]
  rw [sep_comm_l, sep_comm_l _ (wordAt p _), sep_comm_l]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨b, Int.toBytes_length _ _⟩ _

end RaftElection
