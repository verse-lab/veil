module

public import Dispatch
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Dispatch.Input
open GenericLace.Native Std.ExtHashMap

/-- Apart from the two cursor words, dispatch reads these frame fields.
Exhausted frames require no edge or mark at the one-past-end position. -/
def header (i : Input) (frame pass marks bits : W) : Mem 64 → Prop :=
  wordAt (frame+32) i.edges ⋆ (wordAt frame i.low ⋆
    (wordAt (frame+64) i.pos ⋆ (wordAt (frame+8) i.mask ⋆
      (wordAt (pass+104) i.full ⋆ (wordAt (frame+40) marks ⋆
        (if i.idx = i.size then emp else wordAt (marks + (i.idx <<< 3)) bits))))))

private theorem take {p x : W} {Q R : Mem 64 → Prop} {m : Mem 64}
    (h : ((wordAt p x ⋆ Q) ⋆ R) m) : Cell p x m ∧ (Q ⋆ (wordAt p x ⋆ R)) m := by
  rw [sep_assoc] at h
  exact ⟨⟨_, h⟩, by rwa [sep_comm_l]⟩

variable {i : Input} {frame pass marks bits index : W} {R : Mem 64 → Prop} {m : Mem 64}

theorem fields (mem : (i.memory index ⋆ (i.header frame pass marks bits ⋆ R)) m) :
    Cell (frame + 32) i.edges m ∧ Cell frame i.low m ∧
    Cell (frame + 64) i.pos m ∧ Cell (frame + 8) i.mask m ∧
    Cell (pass + 104) i.full m ∧ Cell (frame + 40) marks m ∧
    (i.idx ≠ i.size → Cell (marks + (i.idx <<< 3)) bits m) := by
  rw [sep_comm_l, header] at mem
  obtain ⟨a, mem⟩ := take mem
  obtain ⟨b, mem⟩ := take mem
  obtain ⟨c, mem⟩ := take mem
  obtain ⟨d, mem⟩ := take mem
  obtain ⟨e, mem⟩ := take mem
  obtain ⟨f, mem⟩ := take mem
  refine ⟨a,b,c,d,e,f,fun ne => ?_⟩
  rw [ite_eq_right ne] at mem
  exact ⟨_, mem⟩

theorem routing (cursor : i.cursor = frame+16) (mode : i.action = 0 ∨ i.action = 2)
    (mem : (i.memory i.next ⋆ (i.header frame pass marks bits ⋆ R)) m) :
    Cell (frame + 16) (i.idx + 1) m ∧ Cell (frame + 40) marks m ∧
    Cell (marks + (i.idx <<< 3)) bits m ∧ Cell (frame + 32) i.edges m ∧
    Cell (i.edges + (i.idx <<< 4)) i.ptr m := by
  have ne : i.idx ≠ i.size := by
    intro eq
    rw [action, ite_eq_left eq] at mode
    split at mode <;> try split at mode
    all_goals revert mode; decide
  obtain ⟨edges, _, _, _, _, labels, mark⟩ := fields mem
  simp only [memory, next, ne, ite_false, cursor, sep_assoc] at mem
  refine ⟨⟨_, mem⟩, labels, mark ne, edges, ?_⟩
  rw [sep_comm_l _ (wordAt _ i.ptr), sep_comm_l _ (wordAt _ i.ptr)] at mem
  exact ⟨_, mem⟩

end GenericLasso.Interned.Dispatch.Input
