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
module's labels in a vector, the progress of the search in Veil's progress registry, and the picks
of a counterexample trace. -/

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

/-- The result of a search of `toLace`, as `#model_check` gives it. The picks of the states of a trace
come from `pickSource`, which is built only then. -/
def ofLace {ρ σ κ σₕ : Type} [Display ρ] [Display σ] [Display κ] [Lace.StateFingerprint σ σₕ]
    (th : ρ) (pickSource : Unit → PickSource σ κ) :
    Lace.Result σ κ σₕ (StateViolation κ σ) → ModelCheckingResult σₕ
  | .foundViolation x v t =>
    .foundViolation x v.kind (some (traceToJson th t v (picksOfLast (σₕ := σₕ) (pickSource ()))))
  | .normal distinctStates => .noViolationFound distinctStates .exploredAllReachableStates
  | .reachedDepthBound depth distinctStates =>
    .noViolationFound distinctStates (.earlyTermination (.reachedDepthBound depth))
  | .cancelled => .cancelled

/-- `Lace.findReachableThen` for Veil's commands. The assumptions are checked first: if the theory
violates any, nothing is explored. The state constraints apply before the search, so a state whose
successors are all dropped has none, which can be a deadlock. The search reports to the progress
instance `progressInstanceId`, and `finish` gets the result as JSON, with the picks of the states of
a trace. -/
def findReachableThen {ρ σ κ σₕ α : Type} {m : Type → Type}
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  {T : Type → Type} [Lace.LabelTable κ T] [Display ρ] [Display σ] [Display κ]
  {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  -- The initial states and transitions of `sys` computed with the picks logged (`LogSwitch`), which
  -- the search runs without: the picks of a counterexample trace come from it. It is a thunk, so
  -- that it is built only when there is a trace.
  (pickSource : Unit → PickSource σ κ)
  [fp : Lace.StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (Lace.LogEntry σₕ κ))]
  [MapShard σₕ (Lace.LogEntry σₕ κ) (ShardOf (Lace.LogEntry σₕ κ))] [Inhabited σₕ] [Lean.ToJson σₕ]
  (params : SearchParameters ρ σ)
  (parallelCfg : Option Lace.ParallelConfig)
  (progressInstanceId : Nat)
  (cancelToken : IO.CancelToken)
  (finish : Lean.Json → m α) : m α := do
  let assumptionViolations := params.violatedAssumptions th
  unless assumptionViolations.isEmpty do
    setViolationFound progressInstanceId
    return ← finish <| Lean.toJson <|
      ModelCheckingResult.foundViolation (default : σₕ) (.assumptionFailure assumptionViolations) none
  Lace.findReachableThen (σₕ := σₕ) (ShardOf := ShardOf) (monitor := progressMonitor progressInstanceId cancelToken)
    (toLace (restrictSystemByStateConstraints sys params th) params) parallelCfg fun result =>
      let pickSource := fun _ => (pickSource ()).restrictByStateConstraints params th
      finish (Lean.toJson (ofLace th pickSource result))

end Veil.ModelChecker.Concrete
