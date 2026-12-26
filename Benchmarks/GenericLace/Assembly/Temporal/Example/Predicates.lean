import Common
import Labels

open LassoTarget GenericLasso GenericLasso.Interned

namespace Submission

/-- The fair formula has atoms Enabled toggle, taken toggle and bit.
The second formula has just the state atom bit. -/
def label (k i : Word) : Word :=
  if i = 0 then ((k &&& 1) <<< 2) + 1 else if i = 1 then k else k &&& 1

def packEdge : model.Label → Word
  | .toggle => 2
  | .idle => 0

def query (p : Lean.Name) : Word := if p = `eventuallyFair then 0 else 2

def labels : Labels model.State model.Label := ⟨pack, packEdge, query, label⟩

theorem labels_correct : labels.Correct model := by
  intro p hp
  change p ∈ [model.properties[0]!, model.properties[1]!] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨by decide, ?_⟩
    rintro ⟨b⟩
    let matchesToggle : model.Label → Bool :=
      match model.properties[0]!.atoms.head? with
      | some (.enabled _ f) => f
      | _ => fun _ => false
    let enabled := (((Std.HashSet.emptyWithCapacity : Std.HashSet model.Label).insert .toggle).insert .idle).toList
    have mem : (.toggle : model.Label) ∈ enabled := by simp [enabled]
    have active : enabled.any matchesToggle = true :=
      List.any_eq_true.mpr ⟨_, mem, rfl⟩
    let base := if enabled.any matchesToggle then (∅ : Std.HashSet Nat).insert 0 else ∅
    have hb : base = (∅ : Std.HashSet Nat).insert 0 := by simp [base, active]
    apply Prod.ext
    · cases b <;> rfl
    · cases b
      · change _ = base
        rw [hb]
        rfl
      · change _ = base.insert 2
        rw [hb]
        rfl
  · refine ⟨by decide, ?_⟩
    rintro ⟨b⟩
    cases b <;> rfl

end Submission
