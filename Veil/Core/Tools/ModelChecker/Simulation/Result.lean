module

public import Veil.Core.Tools.ModelChecker.Simulation.Basic
public import Veil.Core.Tools.ModelChecker.Concrete.Picks

public section

namespace Veil.ModelChecker.Simulation
open Lean

/--
Render the verdict in the encoding of `#model_check` (the `ToJson` instance of
`Concrete.CheckResult`), so that both commands produce the same shape for the cases they share.

The `none` case differs: `#model_check` gives an explored-state count and the reason why the search
ended, and simulation has neither. Simulation reports the absence of a violation through
`SimulateResult.terminationReason` and `tracesRun` instead -- see the table on `SimulateResult`.
-/
private def resultToJson {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ]
  (th : ρ) (result : Option (SimulationResult σ κ)) : Json :=
  match result with
  -- Simulation has no state fingerprint, so that field stays `null`.
  | some (.foundViolation violation trace) =>
      foundViolationJson (toJson violation) (Concrete.traceToJson th trace violation)
  | some (.assumptionFailure violates) => foundViolationJson (assumptionFailureJson violates)
  | some .cancelled => Json.mkObj [("result", "cancelled")]
  | none => Json.mkObj [("result", "no_violation_found")]

private def metadataToJsonFields {σ κ : Type} (r : SimulateResult σ κ) : List (String × Json) :=
  let reasonField := r.terminationReason.map fun reason => ("termination_reason", Lean.toJson reason)
  -- Absent for the pure entry points, which do not collect depths.
  let histogramField :=
    if r.depthHistogram.counts.isEmpty then none
    else some ("depth_histogram", Json.mkObj [
      ("bucket_width", Lean.toJson r.depthHistogram.bucketWidth),
      ("counts", Lean.toJson r.depthHistogram.counts)])
  [
    ("traces_run", Lean.toJson r.tracesRun),
    ("num_traces", Lean.toJson r.numTraces),
    ("elapsed_ms", Lean.toJson r.elapsedMs),
    ("seed", Lean.toJson r.seed)
  ] ++ reasonField.toList ++ histogramField.toList

/-- Flatten the result object while keeping simulation metadata at the top level. `th` is the theory
that was simulated. -/
def SimulateResult.toDisplayJson {ρ σ κ : Type} [Display ρ] [Display σ] [Display κ]
  (r : SimulateResult σ κ) (th : ρ) : Json :=
  match resultToJson th r.result with
  | Json.obj kvs => Json.mkObj <| kvs.toList ++ metadataToJsonFields r
  | other => Json.mkObj <| ("result", other) :: metadataToJsonFields r

end Veil.ModelChecker.Simulation
