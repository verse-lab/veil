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
  [fp : StateFingerprint σ σₕ] {ShardOf : Type → Type} [Membership σₕ (ShardOf (LogEntry σₕ))]
  [MapShard σₕ (LogEntry σₕ) (ShardOf (LogEntry σₕ))]
  (parallelCfg : Option ParallelConfig)
  [monitor : Monitor κ]

/-- Search `sys`, then call `finish` with the result and its proof while the search's seen set and
trace log are still referenced. They are released only after `finish` returns.
The caller picks the fingerprint type `σₕ` and its `StateFingerprint` instance, and the
map type of the shards of the parallel search's seen set, which also holds its log, as a function
`ShardOf` of the type of the values. Traces are recovered in `sys`, from the log of the search. -/
def findReachableThen (finish : (result : Result σ κ σₕ ν) → ResultSound sys result → m α) : m α := do
  match parallelCfg with
  | some cfg => do
    let ⟨mctx, h_fin⟩ ← breadthFirstSearchParallel (σₕ := σₕ) (Shard := ShardOf (LogEntry σₕ)) sys cfg
    have h_log : ∃ rep dep, LogInvariants sys mctx.val.globalSeen.get? rep dep ∧
        TerminationSound sys rep mctx.val.base.finished := by
      obtain ⟨rep, dep, h⟩ := mctx.property.2
      exact ⟨rep, dep, h.log_invs, h.termination_sound⟩
    let result := searchResult sys mctx.val.base mctx.val.globalSeen.get? mctx.val.globalSeen.size h_log h_fin
    have h_result : ResultSound sys result :=
      searchResult_sound sys _ _ _ h_log h_fin mctx.property.1.no_violations_of_normal
    return (← keepingThen mctx (finish result h_result)).1
  | none => do
    let ⟨sctx, h_fin⟩ ← breadthFirstSearchSequential (σₕ := σₕ) sys 60000
    have h_log : ∃ rep dep, LogInvariants sys (logLookup sctx.val.log) rep dep ∧
        TerminationSound sys rep sctx.val.base.finished := by
      obtain ⟨rep, dep, h⟩ := sctx.property.2
      exact ⟨rep, dep, h.log_invs, h.termination_sound⟩
    let result := searchResult sys sctx.val.base (logLookup sctx.val.log) sctx.val.log.size h_log h_fin
    have h_result : ResultSound sys result :=
      searchResult_sound sys _ _ _ h_log h_fin (sctx.property.1.no_violations_of_normal sys)
    return (← keepingThen sctx (finish result h_result)).1

end Lace
