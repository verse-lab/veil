module

public import Veil.Refinement.ModelCheck
public meta import Veil.Frontend.DSL.Module.Util.ExecutionWorkflow
public meta import Veil.Util.StreamingInfo

public section
namespace Veil

open Lean

private def Refinement.witnessState [Display σ] [Display τ] (project : σ → τ)
    (index : Nat) (actionLabel : Json) (s : σ) : Json :=
  Json.mkObj [("index", toJson index), ("transition", actionLabel),
    ("fields", ValueDisplay.recordJson "Refinement state"
      [("concrete", Display.display s), ("abstract", Display.display (project s))])]

/-- Adapt the certified verdict to the model checker's progress and trace display. -/
def Refinement.runCommand {ρ σ l ε ρ' τ k ε' : Type} {th : ρ} {th' : ρ'}
    (c : Executable ρ σ l ε th) (a : Executable ρ' τ k ε' th') (project : σ → τ)
    [DecidableEq σ] [Hashable σ] [Display σ] [DecidableEq τ] [Hashable τ] [Display τ]
    [DecidableEq l] [Hashable l] [Display l] (cfg : Option ModelChecker.ParallelConfig)
    (progressId : Nat) (cancelTk : IO.CancelToken) (finish : Json → IO α) : IO α := do
  let some ⟨result, _⟩ ← checkRefinementWithProgress c a project
      (cfg.getD { numSubTasks := ← getNumCores }) progressId cancelTk
    | return ← finish <| Json.mkObj [("result", "cancelled")]
  let some why := result.mismatch
    | return ← finish <| Json.mkObj [("result", "no_violation_found"), ("explored_states", toJson result.explored)]
  let (obligation, states) := match why with
    | .initial s => ("mapped initial state", #[witnessState project 0 "after_init" s])
    | .step s label t => ("mapped step", #[witnessState project 0 "reachable source" s,
                                           witnessState project 1 (Display.display label) t])
  return ← finish <| Json.mkObj [("result", "found_violation"),
    ("violation", Json.mkObj [("kind", "safety_failure"), ("violates", toJson [obligation])]),
    ("trace", Json.mkObj [("states", .arr states)])]

/-- Check whether the concrete system refines the abstract system under the supplied map. -/
scoped syntax (name := checkRefinementCmd) "#check_refinement " (modelCheckMode)?
  term:max &"refines" term:max &"via" term : command

open Elab Command in
@[command_elab checkRefinementCmd, incremental]
meta def elabCheckRefinement : CommandElab := fun stx => withStreamingInfo stx do
  let c : Term := ⟨stx[2]⟩
  let a : Term := ⟨stx[4]⟩
  let project : Term := ⟨stx[6]⟩
  let call ← `(Refinement.runCommand $c $a $project)
  ExecutionWorkflow.run { name := "check_refinement" } .modelCheck none stx
    (ExecutionWorkflow.getModelCheckingMode stx[1]) call (.modelCheck {}) (some { numSubTasks := ← getNumCores })

end Veil
