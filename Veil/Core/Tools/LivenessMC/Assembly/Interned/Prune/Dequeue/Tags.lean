module

public import Partition

@[expose] public section

namespace GenericLasso.Interned.Recheck
open GenericLace.Native Lasso

variable {σ : Type u}

/-- The current generation identifies exactly the current candidate.
All older tags lie below it, so no reset of an unrelated row is needed. -/
structure Tags (keys : List σ) (g : W) (tag : σ → W) (member : σ → Bool) : Prop where
  bounded : ∀ q ∈ keys, tag q ≤ g
  test : ∀ q ∈ keys, tag q = g ↔ member q = true

namespace Tags

theorem initial (keys : List σ) : Tags keys 0 (fun _ => 0) (fun _ => true) :=
  ⟨by simp,by simp⟩

variable {keys : List σ} {g : W} {tag : σ → W} {member : σ → Bool}

theorem fresh (h : Tags keys g tag member) (room : g + 1 ≠ 0) : ∀ q ∈ keys, tag q ≠ g+1 := by
  intro q hq
  have bound := h.bounded q hq
  rw [BitVec.le_def] at bound
  intro eq
  have nonzero : (g+1).toNat ≠ 0 := by
    intro hz
    exact room (BitVec.eq_of_toNat_eq hz)
  rw [eq] at bound
  simp at bound nonzero
  omega

variable [BEq σ] [LawfulBEq σ]

private theorem unchanged (xs : List σ) (q : σ) (outside : q ∉ xs) (new : W) :
    assign new tag xs q = tag q := by
  induction xs generalizing tag with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at outside
    change assign new (enter new x tag) xs q = _
    rw [ih outside.2]
    simp [enter,Ne.symm outside.1]

theorem advance [Hashable σ] (h : Tags keys g tag member) (room : g + 1 ≠ 0)
    (cand : Candidate σ) :
    Tags keys (g+1) (assign (g+1) tag cand.states.toList) cand.states.contains := by
  constructor
  · intro q hq
    by_cases hits : q ∈ cand.states.toList
    · rw [(assigned _ _ _ _).mpr (.inl hits)]
      exact BitVec.le_refl _
    · rw [unchanged _ q hits]
      have bound := h.bounded q hq
      have nonzero : (g+1).toNat ≠ 0 := by
        intro hz
        exact room (BitVec.eq_of_toNat_eq hz)
      rw [BitVec.le_def] at bound ⊢
      simp at nonzero ⊢
      omega
  · exact fun q hq => membership cand _ _ q (h.fresh room q hq)

end Tags
end GenericLasso.Interned.Recheck
