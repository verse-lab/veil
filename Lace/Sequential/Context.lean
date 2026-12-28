module

public import Lace.Core.Log
public import Lace.Util.Function
public import Lace.Util.SizedQueue
public import Std.Data.HashMap

public section

namespace Lace

structure QueueItem (σₕ σ : Type) where
  fingerprint : σₕ
  state : σ
  depth : Nat
deriving BEq, DecidableEq, Repr

/-- The state of a sequential search. Its log doubles as its seen set. -/
structure SequentialSearchContext (σ κ σₕ ν : Type) (T : Type → Type) [fp : StateFingerprint σ σₕ] [LabelTable κ T] where
  base : BaseSearchContext σₕ ν
  /-- The statistics of each label. -/
  actionStats : T ActionStat
  /-- The seen set, with how each seen state was first reached; `recoverTrace` rebuilds a
  counterexample trace from it. -/
  log : Std.HashMap σₕ (LogEntry σₕ)
  queue : SizedQueue (QueueItem σₕ σ)

/-! ### A log held in a hash map -/

section Log

variable {σ κ σₕ ν : Type}

/-- The log held in a hash map. -/
@[expose] def logLookup [BEq σₕ] [Hashable σₕ] (m : Std.HashMap σₕ (LogEntry σₕ)) : LogLookup σₕ :=
  fun y => m[y]?

theorem logLookup_apply [BEq σₕ] [Hashable σₕ]
    {m : Std.HashMap σₕ (LogEntry σₕ)} {y : σₕ} : logLookup m y = m[y]? := rfl

attribute [scoped simp, scoped grind =] logLookup_apply

theorem logLookup_insert [BEq σₕ] [Hashable σₕ] [LawfulBEq σₕ] [LawfulHashable σₕ]
    {m : Std.HashMap σₕ (LogEntry σₕ)} {x : σₕ} {e : LogEntry σₕ} :
    logLookup (m.insert x e) = lookUpdate (logLookup m) x e := by
  funext y ; simp [logLookup, lookUpdate, Std.HashMap.getElem?_insert]

/-- Every fingerprint with a representative is in the map. -/
theorem LogInvariants.mem_of_rep_isSome [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)
    {m : Std.HashMap σₕ (LogEntry σₕ)} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys (logLookup m) rep dep) : ∀ x, (rep x).isSome → x ∈ m := by
  intro x hx ; exact Std.HashMap.mem_iff_isSome_getElem?.mpr (h.rep_mem x hx)

end Log

/-! ### The invariants -/

variable {σ κ σₕ ν : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  (sys : System σ κ ν)

/-- A sequential search context is stable closed if for any reachable state `u`
that has been seen and has been fully processed (i.e., not in the queue, not being
processed), `u` has no violations and all its successors have been seen. -/
abbrev SequentialSearchContext.isStableClosed (sctx : SequentialSearchContext σ κ σₕ ν T)
  -- (Optional) state that is currently being processed
  (stateInTransit : Option σ) : Prop :=
  Function.InjectiveOn fp.view sys.reachable →
    (sctx.base.finished = some .normal ∨ sctx.base.finished = none) →
      ∀ u, sys.reachable u → u ∉ stateInTransit → (fp.view u) ∈ sctx.log →
        (∀ d : Nat, ⟨fp.view u, u, d⟩ ∉ sctx.queue) →
          (sys.expand u).violations = [] ∧
          ∀ l v, (l, v) ∈ (sys.expand u).succs → (fp.view v) ∈ sctx.log

-- TODO conjecture: executable things should not become part of this structure
-- (e.g., arguments), otherwise some reference counting will boom?
structure SequentialSearchContextInvariants
  (stateInTransit : Option σ)
  (sctx : SequentialSearchContext σ κ σₕ ν T)
extends SearchContextInvariants sys (fun (x : σₕ) (st : σ) => ∃ d, ⟨x, st, d⟩ ∈ sctx.queue) (· ∈ sctx.log)
where
  -- NOTE: should be strengthened to talk about depth, with this
  -- being a special case
  init_states_included : ∀ s ∈ sys.initStates, (fp.view s) ∈ sctx.log
  terminate_empty_queue : sctx.base.finished = some .normal → sctx.queue.isEmpty
  stable_closed : sctx.isStableClosed sys stateInTransit

/-- The log of a sequential search describes, through the representatives `rep`, the states
the search has queued and the violation it has ended with, if any. Kept apart from
`SequentialSearchContextInvariants`, since it is preserved for a growing `rep`. -/
structure SequentialSearchContext.LogSound (sctx : SequentialSearchContext σ κ σₕ ν T)
    (rep : σₕ → Option σ) (dep : σₕ → Nat) : Prop where
  termination_sound : TerminationSound sys rep sctx.base.finished
  log_invs : LogInvariants sys (logLookup sctx.log) rep dep
  queue_rep : ∀ item ∈ sctx.queue, rep item.fingerprint = some item.state

abbrev LawfulSequentialSearchContext (stateInTransit : Option σ := .none) : Type :=
  Subtype (α := SequentialSearchContext σ κ σₕ ν T) fun sctx =>
    SequentialSearchContextInvariants sys stateInTransit sctx ∧ ∃ rep dep, sctx.LogSound sys rep dep

end Lace
