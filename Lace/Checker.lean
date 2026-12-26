module

public import Lace.Core.Result
public import Lace.Sequential.Search
public import Lace.MapReduce.Search

public section

namespace Lace

/-! ## Model Checker

This module provides the main entry point for model checking, dispatching to
either the sequential or parallel implementation based on configuration. -/

/-- Run `act`, and only then let go of `keep`, which is part of the result. If inlined, the caller
would take the pair apart right away and release `keep` before `act` runs; a function that just
ignored `keep` would not work either, since the compiler drops unused parameters. -/
@[noinline] private def keepingThen {m : Type → Type} [Monad m] {α β : Type} (keep : β) (act : m α) :
    m (α × β) := do
  let a ← act
  pure (a, keep)

variable {σ κ σₕ ν α : Type} {m : Type → Type}
  [Monad m] [MonadLiftT BaseIO m] [MonadLiftT IO m]
  -- The search loops are defined by `partial_fixpoint`, which needs these; `IO` has them
  [∀ α, Lean.Order.CCPO (m α)] [Lean.Order.MonoBind m]
  {T : Type → Type} [LabelTable κ T]
  (sys : System σ κ ν)
  [fp : StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (LogEntry σₕ κ))]
  [MapShard σₕ (LogEntry σₕ κ) (ShardOf (LogEntry σₕ κ))]
  (parallelCfg : Option ParallelConfig)
  [monitor : Monitor κ]

/-- Search `sys`, then `finish` on the result while the search's data structures (the seen
set, the log for recovering traces) are still referenced; they are released only after `finish`
returns. The caller picks the fingerprint type `σₕ` and its `StateFingerprint` instance, and the
map type of the shards of the parallel search's seen set, which also holds its log, as a function
`ShardOf` of the type of the values. Traces are recovered in `sys`, from the log of the search. -/
def findReachableThen (finish : Result σ κ σₕ ν → m α) : m α := do
  match parallelCfg with
  | some cfg => do
    let ⟨mctx, h_fin⟩ ← breadthFirstSearchParallel (σₕ := σₕ) (Shard := ShardOf (LogEntry σₕ κ)) sys cfg
    let result := searchResult sys mctx.val.base mctx.val.globalSeen.get? mctx.val.globalSeen.size
      (mctx.property.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.log_invs, h.termination_sound⟩) h_fin
    return (← keepingThen mctx (finish result)).1
  | none => do
    let ⟨sctx, h_fin⟩ ← breadthFirstSearchSequential (σₕ := σₕ) sys 60000
    let result := searchResult sys sctx.val.base (logLookup sctx.val.log) sctx.val.log.size
      (sctx.property.2.elim fun rep h => h.elim fun dep h => ⟨rep, dep, h.log_invs, h.termination_sound⟩) h_fin
    return (← keepingThen sctx (finish result)).1

end Lace
