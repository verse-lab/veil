module

public import Result
public meta import Veil.Frontend.DSL.Module.Elaborators.Core
import all Veil.Frontend.DSL.Module.Elaborators.Core

/-!
Capture exactly the input to sequential Lace, independently of any code generator.
The specification is compiled before importing a proposed implementation.
-/

@[expose] public section

namespace LaceSpec

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete
open ActionCodegen

abbrev Word := BitVec 64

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

namespace Model

variable (model : Model ρ σ κ)

abbrev State (_ : Model ρ σ κ) := σ
abbrev Edges (_ : Model ρ σ κ) := Transitions κ Int σ
abbrev Result (_ : Model ρ σ κ) := Option (ModelCheckingResult ρ σ κ Nat)

/-- The whole ordered transition relation at one state, including failures. -/
def actions (s : σ) : model.Edges := model.system.tr model.theoryValue s

/-- The actual sequential result, including recovery of counterexamples and their picks.
The outer option distinguishes exhausted fuel from every completed result. -/
def check (fuel : Nat) : model.Result :=
  letI := model.fingerprint
  letI := model.labels
  Search.boundedResult (σₕ := Nat) (T := model.table) model.system model.params model.picks fuel

/-- Only the chosen theory is specialized. Leave all other theory values untouched. -/
noncomputable def checkWith (actions : σ → model.Edges) (fuel : Nat) : model.Result := by
  classical
  let tr := fun th => if th = model.theoryValue then actions else model.system.tr th
  exact { model with system := { model.system with tr } }.check fuel

theorem replace_actions (tr : σ → model.Edges) (h : ∀ s, tr s = model.actions s) (fuel : Nat) :
    model.checkWith tr fuel = model.check fuel := by
  classical
  have eq : (fun th => if th = model.theoryValue then tr else model.system.tr th) =
      model.system.tr := by
    funext th s
    split
    · subst th
      exact h s
    · rfl
  unfold checkWith
  dsimp only
  rw [eq]

end Model

end LaceSpec

end

public meta section
open Lean Elab Command Veil

/-- Generate a reference from the same closed instantiation and theory as #mc_config. -/
elab "#lace_spec " name:ident " := " modId:ident inst:term:max th:term:max : command => do
  let some em ← getExecutableModule? modId.getId
    | throwErrorAt modId "expected a Veil module with #gen_executable"
  withOpenNamespaces [`Veil, em.name] do
    let instantiation ← `(__veil_instantiation_of% $modId $inst)
    let ref ← mkExecutionCall em {} instantiation th fun ctx => do
      let picks ← mkPickSourceTerm em ctx.instSortArgs ctx.theoryArg
      `(LaceSpec.capture $(ctx.sysWithoutLog) $(ctx.searchParams) (fun _ => $picks))
    elabCommand (← `(command| def $name := $ref))
