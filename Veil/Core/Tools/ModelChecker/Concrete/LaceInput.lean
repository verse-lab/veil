module

public import Veil.Core.Tools.ModelChecker.Concrete.Checker

/-!
The closed input to the sequential safety checker. Capture it in the model
owner's module, before importing any proposed implementation or ISA semantics.
-/

@[expose] public section

namespace LaceSpec

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete

/-- An executable Veil instance, with the properties and pick source used by Lace. -/
structure Model (ρ σ κ : Type) where
  theoryValue : ρ
  system : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) theoryValue
  params : SearchParameters ρ σ
  picks : Unit → PickSource σ κ
  fingerprint : StateFingerprint σ Nat
  table : Type → Type
  labels : LabelTable κ table

variable {ρ σ κ : Type}

def capture {th : ρ}
    (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
    (params : SearchParameters ρ σ) (picks : Unit → PickSource σ κ)
    [fp : StateFingerprint σ Nat] [FinEncodableInjOnly κ] [lt : LabelTable κ (LabelVector κ)] : Model ρ σ κ :=
  ⟨th, sys, params, picks, fp, LabelVector κ, lt⟩

end LaceSpec
