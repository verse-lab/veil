module

public import WitnessReport
import all Lasso.SCC.StreettPrune

/-! A stem walk reports success by reaching the end. A loop walk also
requires the selector and property mask test. Failure at any stage has
exactly the same return value as Lean's report builder. -/
@[expose] public section

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso Stitch

variable {σ : Type u} {L : Type w} [BEq σ] (s : Snapshot σ L)

theorem identity_stem (stem : List σ) {x : Summary} (h : walk s none stem = some x) :
    x = Summary.start s := by
  rw [walk] at h
  generalize pairs none stem = es at h
  induction es with
  | nil => exact (Option.some.inj h).symm
  | cons e es ih =>
    have skip : (Summary.start s).add Answer.init.edge = Summary.start s :=
      congrArg Walker.tally (Walker.merge_init ⟨⟨0,0,0,0⟩,.start s⟩)
    simp only [evaluate,answer,show Answer.init.admitted = true from rfl,Bool.and_true,skip] at h
    split at h
    · exact ih h
    contradiction

def valid [Inhabited σ] (stem loop : List σ) : Prop :=
  shape s.starts stem loop ∧ (walk s none stem).isSome ∧
    ∃ x, walk s loop.head? loop = some x ∧ Summary.test s x

variable [Hashable σ] [Inhabited σ]

theorem valid_iff (fit : FitsSpec s) (stem loop : List σ) :
    valid s stem loop ↔ s.passes stem loop := by
  rw [valid,passes_iff _ fit]
  have ok : (walk s none stem).isSome ↔ walk s none stem = some (Summary.start s) := by
    constructor
    · intro h
      obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp h
      exact eq.trans (congrArg some (identity_stem s stem eq))
    · intro h;rw [h];rfl
  rw [ok]
  cases loop with
  | nil => cases stem <;> simp [shape]
  | cons a as =>
    simp only [List.head?_cons,Option.some.injEq]
    grind

variable [LawfulBEq σ] [LawfulHashable σ]

theorem build_iff (fit : FitsSpec s) (stem : List σ) (explored : Nat)
    (verdict : Bool) (correct : verdict ↔ valid s stem s.cycle) :
    buildResult s.cs s.cycGraph s.succs s.edgeMarks s.starts s.wit s.options s.anchor stem explored =
      if verdict then .nonEmpty stem (s.anchor :: s.cycle) else .empty explored := by
  have agree := Bool.eq_iff_iff.mpr (correct.trans (valid_iff s fit stem s.cycle))
  rw [s.result_eq,Snapshot.result,agree]

end GenericLasso.Interned.Path.Validate
