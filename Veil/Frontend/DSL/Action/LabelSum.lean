module

public import Veil.Frontend.DSL.State.Types

@[expose] public section

namespace Veil

/-- Internal nodes of a wide action label. Enumeration visits the left subtree first.
Only the leaf constructor and its fields are visible in traces and serialization. -/
inductive LabelSum (α β : Type) where
  | left (value : α)
  | right (value : β)
  deriving DecidableEq, Hashable, Enumeration, FinEncodableInjOnly, Inhabited

def LabelSum.elim (x : LabelSum α β) (l : α → γ) (r : β → γ) : γ :=
  match x with
  | .left a => l a
  | .right b => r b

instance [Repr α] [Repr β] : Repr (LabelSum α β) where
  reprPrec x n := x.elim (reprPrec · n) (reprPrec · n)

instance [Lean.ToJson α] [Lean.ToJson β] : Lean.ToJson (LabelSum α β) where
  toJson x := x.elim Lean.toJson Lean.toJson

instance [Display α] [Display β] : Display (LabelSum α β) where
  display x := x.elim Display.display Display.display

theorem LabelSum.exists_iff (P : LabelSum α β → Prop) :
    (∃ l, P l) ↔ (∃ a, P (.left a)) ∨ (∃ b, P (.right b)) := by
  constructor
  · rintro ⟨a | b, h⟩
    · exact .inl ⟨a, h⟩
    · exact .inr ⟨b, h⟩
  · rintro (⟨a, h⟩ | ⟨b, h⟩) <;> exact ⟨_, h⟩

end Veil
