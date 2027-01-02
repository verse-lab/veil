module

public import Lace.Checker
public import Lace.Util.VectorModify
public import Veil.Core.Tools.ModelChecker.Concrete.Picks
public import Veil.Core.Tools.ModelChecker.Concrete.Progress
public import Veil.Core.Tools.ModelChecker.LaceSystem
public import Veil.Frontend.DSL.State.Types

@[expose] public section

/-! # Running the model checker on a Veil module

The search of `Lace` runs on `toLace`. The rest is what Veil adds to it: the statistics of a
module's labels in a vector, the progress of the search in Veil's progress registry, the picks of a
counterexample trace, and the JSON of the result. -/

namespace Veil.ModelChecker.Concrete

/-- A table with an entry for every label, at the label's encoding. -/
abbrev LabelVector (κ : Type u) [enc : FinEncodableInjOnly κ] (α : Type) := Vector α enc.card

/-- O(1) `modify`. Selected when `FinEncodableInjOnly κ` is available, as for the labels of a Veil
module. -/
instance [instf : FinEncodableInjOnly κ] [inste : Enumeration κ] : Lace.LabelTable κ (LabelVector κ) where
  replicate a := Vector.replicate instf.card a
  modify label f vec :=
    let idx := instf.encode label
    vec.modify idx.val f idx.isLt
  zipWith f vec1 vec2 := vec1.zipWith f vec2
  toList vec := inste.allValues.map fun label => (label, vec[instf.encode label])

/-- What `#model_check` finds. The caller makes the JSON of it, so only the caller needs `Display`
for the theory and the states. -/
inductive CheckResult (ρ σ κ σₕ : Type) where
  /-- The theory violates these assumptions, and nothing was explored. -/
  | assumptionFailure (violates : List Lean.Name)
  /-- The result of the search. The JSON of a trace also shows the theory, and the picks that led to
  its states, which come from `pickSource`. -/
  | searched (result : Lace.Result σ κ σₕ (StateViolation κ σ)) (theory : ρ)
      (pickSource : Unit → PickSource σ κ)

open Lean in
instance {ρ σ κ σₕ : Type} [Display ρ] [Display σ] [Display κ] [Lace.StateFingerprint σ σₕ] [ToJson σₕ] :
    ToJson (CheckResult ρ σ κ σₕ) where
  toJson
    | .assumptionFailure violates => foundViolationJson (assumptionFailureJson violates)
    | .searched (.foundViolation x v t) th pickSource =>
      foundViolationJson (toJson v) (traceToJson th t v (picksOfLast (σₕ := σₕ) (pickSource ()))) (toJson x)
    | .searched (.normal stats) .. => Json.mkObj
        [ ("result", "no_violation_found"),
          ("explored_states", toJson stats.distinctStates),
          ("termination_reason", Json.mkObj [("kind", "explored_all_reachable_states")]) ]
    | .searched (.reachedDepthBound depth stats) .. => Json.mkObj
        [ ("result", "no_violation_found"),
          ("explored_states", toJson stats.distinctStates),
          ("termination_reason", Json.mkObj
            [ ("kind", "early_termination"),
              ("condition", Json.mkObj [("kind", "reached_depth_bound"), ("depth", toJson depth)]) ]) ]
    | .searched .cancelled .. => Json.mkObj [("result", "cancelled")]

/-- `Lace.findReachableThen` for Veil's commands. The assumptions are checked first: if the theory
violates any, nothing is explored. The state constraints apply before the search, so a state whose
successors are all dropped has none, which can be a deadlock. A search with a `maxDepth` checks the
states at that depth like any other, but does not go on from them. The search reports to the progress
instance `progressInstanceId`, and `finish` gets the result, with `pickSource` restricted in the same way. -/
-- As a compile-time constant, `params` has no reference counts for the workers to contend for.
@[specialize params]
def findReachableThen {ρ σ κ σₕ α : Type} {m : Type → Type}
  [Monad m] [MonadLiftT IO m] [Lace.MonadTaskSpawn m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  {T : Type → Type} [Lace.LabelTable κ T] [Display κ]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  -- The initial states and transitions of `sys` computed with the picks logged (`LogSwitch`), which
  -- the search runs without: the picks of a counterexample trace come from it. It is a thunk, so
  -- that it is built only when there is a trace.
  (pickSource : Unit → PickSource σ κ)
  [fp : Lace.StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (Lace.LogEntry σₕ))]
  [MapShard σₕ (Lace.LogEntry σₕ) (ShardOf (Lace.LogEntry σₕ))]
  (params : SearchParameters ρ σ)
  (maxDepth : Option Nat)
  (parallelCfg : Option Lace.ParallelConfig)
  (progressInstanceId : Nat)
  (cancelToken : IO.CancelToken)
  (finish : CheckResult ρ σ κ σₕ → m α) : m α := do
  let assumptionViolations := params.violatedAssumptions th
  unless assumptionViolations.isEmpty do
    setViolationFound progressInstanceId
    return ← finish (.assumptionFailure assumptionViolations)
  Lace.findReachableThen (σₕ := σₕ) (ShardOf := ShardOf) (opts := { maxDepth })
    (monitor := progressMonitor progressInstanceId cancelToken)
    (toLace (restrictSystemByStateConstraints sys params th) params) parallelCfg fun result _ =>
      finish <| .searched result th fun _ => (pickSource ()).restrictByStateConstraints params th

end Veil.ModelChecker.Concrete
