module

public import Veil.Core.Tools.ModelChecker.LaceSystem
public import Veil.Util.Histogram

public section

namespace Veil.ModelChecker.Simulation
open Lean

structure SimulateConfig where
  /-- Number of traces to attempt, stopping early on a violation or cancellation. -/
  numTraces : Nat := 10000
  /-- Maximum number of action transitions per trace; the initial state has depth 0. -/
  maxSteps : Nat := 100
  /-- `#simulate` generates a fresh seed when this is 0; a nonzero seed enables replay. -/
  seed : Nat := 0
deriving Inhabited, Repr

inductive SimulationResult (σ κ : Type) where
  | cancelled
  /-- The concrete theory is invalid, before any trace is attempted. -/
  | assumptionFailure (violates : List Name)
  /-- A violation of the last state of the trace. -/
  | foundViolation (violation : StateViolation κ σ) (viaTrace : Lace.Trace σ κ)

inductive SimulationTerminationReason where
  | noInitialStates
deriving Inhabited, Hashable, BEq, Repr

instance : ToJson SimulationTerminationReason where
  toJson
    | .noInitialStates => Json.mkObj [("kind", "no_initial_states")]

/-- An empty depth histogram for a run with the given per-trace step budget.
Depths range over `0 … maxSteps + 1`; the `+1` covers a failing assertion step. -/
def depthHistogramFor (maxSteps : Nat) : Histogram := Histogram.forRange (maxSteps + 2)

/--
The outcome of a `#simulate` run, together with the metadata reported to the user:

| Situation              | `result`                       | `terminationReason`     |
| ---------------------- | ------------------------------ | ----------------------- |
| Invalid theory         | `some (.assumptionFailure ..)` | `none`                  |
| Violation found        | `some (.foundViolation ..)`    | `none`                  |
| Cancelled              | `some .cancelled`              | `none`                  |
| Trace budget exhausted | `none`                         | `none`                  |
| No initial states      | `none`                         | `some .noInitialStates` |

If the trace budget is exhausted, `tracesRun = numTraces`.
-/
structure SimulateResult (σ κ : Type) where
  result : Option (SimulationResult σ κ)
  tracesRun : Nat
  numTraces : Nat
  elapsedMs : Nat
  seed : Nat
  terminationReason : Option SimulationTerminationReason := none
  /-- Depths reached by the traces that ran. Empty for the pure entry points, which
  do not collect it. -/
  depthHistogram : Histogram := {}

end Veil.ModelChecker.Simulation
