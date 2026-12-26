import Common
import Labels

open LassoTarget GenericLasso GenericLasso.Interned

namespace Submission

/-- Each property has a single state atom. Both edge masks are empty. -/
def label (k i : Word) : Word :=
  if i = 0 then k &&& 1
  else if i = 2 then if k &&& 3 = 3 then 1 else 0
  else 0

def packEdge (_ : model.Label) : Word := 0

def query (p : Lean.Name) : Word := if p = `high then 0 else 2

def labels : Labels model.State model.Label := ⟨pack, packEdge, query, label⟩

theorem labels_correct : labels.Correct model := by
  intro p hp
  change p ∈ [model.properties[0]!, model.properties[1]!] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  all_goals
    refine ⟨by decide, ?_⟩
    rintro ⟨phase, ready⟩
    cases phase <;> cases ready <;> rfl

end Submission
