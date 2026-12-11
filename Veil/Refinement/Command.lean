module

-- Unfold JSON lookup and string comparison in the proof about the displayed tag.
import all Init.Data.Ord.String
import all Lean.Data.Json.Basic
public import Veil.Refinement.ModelCheck
public meta import Veil.Frontend.DSL.Module.Util.ExecutionWorkflow
public meta import Veil.Util.StreamingInfo

public section
namespace Veil

open Lean

namespace Refinement

variable {ρ σ l ε ρ' τ k ε' : Type} {th : ρ} {th' : ρ'}
    (c : Executable ρ σ l ε th) (a : Executable ρ' τ k ε' th') (mapping : RefinementMap σ τ l k)

/-- Both execution modes pass this result to the same JSON encoder. Only a
completed search carries a verdict about the supplied refinement map. -/
inductive CommandResult where
  | cancelled
  | completed (result : CertifiedResult c a mapping)

private def witnessState [Display σ] [Display τ] (index : Nat) (actionLabel : Json)
    (s : σ) (images : List τ) : Json :=
  Json.mkObj [("index", toJson index), ("transition", actionLabel),
    ("fields", ValueDisplay.recordJson "Refinement state"
      [("concrete", Display.display s), ("abstract", match images with
          | [u] => Display.display u
          | us => Display.display us)])]

variable {c a mapping} [Display σ] [Display τ] [Display l]

private def violationJson (mapping : RefinementMap σ τ l k) (why : Mismatch σ τ l) : Json :=
  let (obligation, states) := match why with
    | .initial s => ("mapped initial state", #[witnessState 0 "after_init" s (mapping.states s)])
    | .step s u label t => ("mapped step", #[witnessState 0 "reachable source" s [u],
                                           witnessState 1 (Display.display label) t (mapping.states t)])
  Json.mkObj [("result", "found_violation"),
    ("violation", Json.mkObj [("kind", "safety_failure"), ("violates", toJson [obligation])]),
    ("trace", Json.mkObj [("states", .arr states)])]

private def commandJson : CommandResult c a mapping → Json
  | .cancelled => Json.mkObj [("result", "cancelled")]
  | .completed ⟨result, _⟩ =>
      match result.mismatch with
      | none => Json.mkObj [("result", "no_violation_found"), ("explored_states", toJson result.explored)]
      | some why => violationJson mapping why

instance : ToJson (CommandResult c a mapping) where
  toJson := private commandJson

/-- The actual tag read by the model-checking UI agrees in both directions
with initialization and CSLib simulation under the chosen action map.
This covers both ways to fail, including a missing initial image. -/
theorem checkRefinementCommand_iff (result : CertifiedResult c a mapping) :
    let tag := (toJson (CommandResult.completed result)).getObjValD "result"
    (tag = .str "no_violation_found" ↔ MappedSimulation c a mapping) ∧
    (tag = .str "found_violation" ↔ ¬ MappedSimulation c a mapping) := by
  rw [← checkRefinement_iff c a mapping result]
  rcases result with ⟨⟨n, _ | why⟩, _⟩
  · change (Json.str "no_violation_found" = _ ↔ true = true) ∧
      (Json.str "no_violation_found" = _ ↔ ¬ true = true)
    simp
  · change (Json.str "found_violation" = _ ↔ false = true) ∧
      (Json.str "found_violation" = _ ↔ ¬ false = true)
    simp

/-- Cancellation produces a distinct tag and entails no simulation claim. -/
theorem checkRefinementCommand_cancelled :
    (toJson (CommandResult.cancelled (c := c) (a := a) (mapping := mapping))).getObjValD "result" =
      .str "cancelled" := by rfl

variable (c a mapping)

/-- Preserve the certificate until the shared execution workflow encodes the result. -/
def runCommand [DecidableEq σ] [Hashable σ] [DecidableEq τ] [DecidableEq l] [Hashable l]
    (cfg : Option ModelChecker.ParallelConfig) (progressId : Nat) (cancelTk : IO.CancelToken)
    (finish : CommandResult c a mapping → IO α) : IO α := do
  let some result ← checkRefinementWithProgress c a mapping
      (cfg.getD { numSubTasks := ← getNumCores }) progressId cancelTk
    | return ← finish .cancelled
  finish (.completed result)

end Refinement

/-- Check whether the concrete system refines the abstract system under the supplied state and action maps. -/
scoped syntax (name := checkRefinementCmd) "#check_refinement " (modelCheckMode)?
  term:max &"refines" term:max &"via" term : command

open Elab Command in
@[command_elab checkRefinementCmd, incremental]
meta def elabCheckRefinement : CommandElab := fun stx => withStreamingInfo stx do
  let c : Term := ⟨stx[2]⟩
  let a : Term := ⟨stx[4]⟩
  let mapping : Term := ⟨stx[6]⟩
  let call ← `(Refinement.runCommand $c $a $mapping)
  ExecutionWorkflow.run { name := "check_refinement" } .modelCheck none stx
    (ExecutionWorkflow.getModelCheckingMode stx[1]) call (.modelCheck {}) (some { numSubTasks := ← getNumCores })

end Veil
