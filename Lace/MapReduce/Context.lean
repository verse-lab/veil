module

public import Lace.Core.Log
public import Lace.Util.Function
public import Lace.Util.ShardedMapUInt

public section

namespace Lace

/-- A queue item for the MapReduce checker, without the depth field.
    In MapReduce BFS, all items in the frontier share the same depth,
    tracked externally via `currentFrontierDepth`. The item carries the log entry of its state, so
    that the merge of a BFS round keeps, for each fingerprint, the entry of the very state it
    keeps in the frontier. -/
inductive MapReduceQueueItem (σₕ σ κ : Type) where
  /-- An initial state. -/
  | init (fingerprint : σₕ) (state : σ) (entry : LogEntry σₕ)
    (h : ∃ i, entry = .init i := by exact ⟨_, rfl⟩)
  /-- A state that a transition leads to, with the label of the transition. The merge counts the
  first item it keeps for a fingerprint under it. -/
  | step (fingerprint : σₕ) (state : σ) (entry : LogEntry σₕ) (label : κ)
    (h : ∃ p i, entry = .step p i := by exact ⟨_, _, rfl⟩)
deriving Repr

namespace MapReduceQueueItem

variable {σₕ σ κ : Type}

@[expose, inline] def fingerprint : MapReduceQueueItem σₕ σ κ → σₕ
  | .init x .. | .step x .. => x

@[expose, inline] def state : MapReduceQueueItem σₕ σ κ → σ
  | .init _ s .. | .step _ s .. => s

/-- How the search reached the state, for the log. -/
@[expose, inline] def entry : MapReduceQueueItem σₕ σ κ → LogEntry σₕ
  | .init _ _ e _ | .step _ _ e .. => e

section

variable (x : σₕ) (s : σ) (e : LogEntry σₕ) (l : κ)

theorem fingerprint_init (h) : (init x s e h : MapReduceQueueItem σₕ σ κ).fingerprint = x := rfl
theorem fingerprint_step (h) : (step x s e l h).fingerprint = x := rfl
theorem state_init (h) : (init x s e h : MapReduceQueueItem σₕ σ κ).state = s := rfl
theorem state_step (h) : (step x s e l h).state = s := rfl
theorem entry_init (h) : (init x s e h : MapReduceQueueItem σₕ σ κ).entry = e := rfl
theorem entry_step (h) : (step x s e l h).entry = e := rfl

end

end MapReduceQueueItem

attribute [scoped simp, scoped grind =] MapReduceQueueItem.fingerprint_init MapReduceQueueItem.fingerprint_step
  MapReduceQueueItem.state_init MapReduceQueueItem.state_step MapReduceQueueItem.entry_init
  MapReduceQueueItem.entry_step

/-- The seen set of the parallel search, which is also its log: for each fingerprint it has seen,
how the search first reached a state of that fingerprint, in `numShards` shards of type `Shard`. -/
abbrev MapReduceGlobalSeen (σₕ Shard : Type) [Hashable σₕ] [Membership σₕ Shard] (numShards : PosUSize) : Type :=
  ShardedMapUSize σₕ (LogEntry σₕ) Shard numShards

structure MapReduceSearchContextMain (σ κ σₕ ν : Type) (T : Type → Type) (Shard : Type) [fp : StateFingerprint σ σₕ] [LabelTable κ T]
    [Membership σₕ Shard] (numShards : PosUSize) where
  base : BaseSearchContext σₕ ν
  /-- The `statesGenerated` of each label, which the workers count. -/
  statesGenerated : T Nat
  /-- The `distinctStates` of each label, which the merge of each round counts, since only the merge
  knows which states of the round are new. -/
  distinctStates : T Nat
  tovisitLen : Nat
  tovisit : List (MapReduceQueueItem σₕ σ κ)
  /-- The seen set, which is also the log: how the search first reached each state it has seen,
  by fingerprint; `recoverTrace` rebuilds a counterexample trace from it. -/
  globalSeen : MapReduceGlobalSeen σₕ Shard numShards

/-- The state of a worker of the parallel search. -/
structure MapReduceSearchContextLocal (σ κ σₕ ν : Type) (T : Type → Type) [fp : StateFingerprint σ σₕ] [LabelTable κ T] where
  base : BaseSearchContext σₕ ν
  /-- The `statesGenerated` of each label, over the states the worker has processed. -/
  statesGenerated : T Nat
  /-- The fingerprints of the states in `queue`, to deduplicate within the worker. -/
  seen : Std.HashSet σₕ
  /-- The states the worker found new, each with its log entry. -/
  queue : List (MapReduceQueueItem σₕ σ κ)

/-! ### Merging the base contexts of the workers -/

namespace BaseSearchContext

variable {σₕ ν : Type}

/-- Merge the outcome and the found states of `ctx2` into `ctx1`, keeping the depth of `ctx1`. -/
@[expose] def merge (ctx1 ctx2 : BaseSearchContext σₕ ν) : BaseSearchContext σₕ ν :=
  { finished := ctx1.finished.or ctx2.finished,
    currentFrontierDepth := ctx1.currentFrontierDepth,
    statesFound := ctx1.statesFound + ctx2.statesFound }

theorem merge_foldl_description
  (acc : BaseSearchContext σₕ ν) (ctxs : List (BaseSearchContext σₕ ν)) :
  let res := ctxs.foldl (init := acc) merge
  res.finished = acc.finished.or ((ctxs.find? (·.hasFinished)).bind (fun x => x.finished)) := by
  dsimp only
  induction ctxs generalizing acc with
  | nil => simp [List.foldl]
  | cons ctx ctxs ih =>
    dsimp [List.foldl, List.find?, hasFinished]
    rw [ih] ; clear ih
    unfold merge ; dsimp
    rcases acc.finished with _ | _
    on_goal 2=> rfl
    dsimp ; rcases h : ctx.finished with _ | _
    on_goal 2=> grind
    dsimp ; rfl

end BaseSearchContext

/-! ### The invariants -/

variable {σ κ σₕ ν : Type} {T : Type → Type}
  [fp : StateFingerprint σ σₕ]
  [LabelTable κ T]
  {Shard : Type} [Membership σₕ Shard] {numShards : PosUSize}
  (sys : System σ κ ν)

/-- A map-reduce main context is stable closed if for any reachable state `u`
that has been seen (in globalSeen) and has been fully processed (i.e., not in the
frontier), `u` has no violations and all its successors have been seen. -/
abbrev MapReduceSearchContextMain.isStableClosed (mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards) : Prop :=
  Function.InjectiveOn fp.view sys.reachable →
    (mctx.base.finished = some .normal ∨ mctx.base.finished = none) →
      ∀ u, sys.reachable u → (fp.view u) ∈ mctx.globalSeen →
        (∀ item ∈ mctx.tovisit, item.fingerprint ≠ fp.view u) →
          (sys.expand u).violations = [] ∧
          ∀ l v, (l, v) ∈ (sys.expand u).succs → (fp.view v) ∈ mctx.globalSeen

structure MapReduceSearchContextMainInvariants
  (mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards)
extends SearchContextInvariants sys (fun (x : σₕ) (st : σ) => ∃ item ∈ mctx.tovisit, item.fingerprint = x ∧ item.state = st) (· ∈ mctx.globalSeen)
where
  init_states_included : ∀ s ∈ sys.initStates, (fp.view s) ∈ mctx.globalSeen
  terminate_empty_queue : mctx.base.finished = some .normal → mctx.tovisit.isEmpty
  stable_closed : mctx.isStableClosed sys
  tovisit_len : mctx.tovisitLen = mctx.tovisit.length

/-- The log of a parallel search, its seen set, describes through the representatives `rep` the
states on its frontier and the violation it has ended with, if any. Kept apart from
`MapReduceSearchContextMainInvariants`, since it is preserved for a growing `rep`. -/
structure MapReduceSearchContextMain.LogSound [MapShard σₕ (LogEntry σₕ) Shard]
    (mctx : MapReduceSearchContextMain σ κ σₕ ν T Shard numShards)
    (rep : σₕ → Option σ) (dep : σₕ → Nat) : Prop where
  termination_sound : TerminationSound sys rep mctx.base.finished
  log_invs : LogInvariants sys (ShardedMapUSize.get? mctx.globalSeen) rep dep
  tovisit_rep : ∀ item ∈ mctx.tovisit, rep item.fingerprint = some item.state

abbrev LawfulMapReduceSearchContextMain [MapShard σₕ (LogEntry σₕ) Shard] : Type :=
  Subtype (α := MapReduceSearchContextMain σ κ σₕ ν T Shard numShards) fun mctx =>
    MapReduceSearchContextMainInvariants sys mctx ∧ ∃ rep dep, mctx.LogSound sys rep dep

structure MapReduceSearchContextLocalInvariants
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards)
  (visited : MapReduceQueueItem σₕ σ κ → Prop)
  (lctx : MapReduceSearchContextLocal σ κ σₕ ν T)
extends SearchContextInvariants sys (fun (x : σₕ) (st : σ) => ∃ item ∈ lctx.queue, item.fingerprint = x ∧ item.state = st)
  (fun h => ∃ item ∈ lctx.queue, item.fingerprint = h)
where
  not_explored_all : lctx.base.finished ≠ some .normal   -- OK, but why?
  tovisit_globalSeen_disjoint : ∀ item ∈ lctx.queue, item.fingerprint ∉ globalSeen
  -- NOTE: This might be eventually removed
  tovisit_seen_same_domain : ∀ fpSt, fpSt ∈ lctx.seen ↔ ∃ item ∈ lctx.queue, item.fingerprint = fpSt
  /-- If the worker has found no violation, every visited state passed its violation check
  and all its successors were collected. -/
  successor_collected : lctx.base.finished = none → ∀ item, visited item →
    (sys.expand item.state).violations = [] ∧
    ∀ (l : κ) (v : σ), (l, v) ∈ (sys.expand item.state).succs →
      ((fp.view v) ∈ globalSeen ∨
        fp.view v ∈ lctx.seen)

/-- What a worker's results say through the representatives `rep`: each queued item's label and
state come from the recorded transition of its parent's representative, and the violation it has
ended with, if any, is one of the representative of its fingerprint. -/
structure MapReduceSearchContextLocal.LogSound (lctx : MapReduceSearchContextLocal σ κ σₕ ν T)
    (rep : σₕ → Option σ) : Prop where
  termination_sound : TerminationSound sys rep lctx.base.finished
  entries_sound : ∀ item ∈ lctx.queue, ∃ p l i sp, item = .step item.fingerprint item.state (.step p i) l ∧
    rep p = some sp ∧ (sys.expand sp).succs[i]? = some (l, item.state)

/-- A worker's context with its invariants, and its `LogSound` for any `rep` that maps the items
it has processed (`visited`) to their states, so that the merge can apply it to the
representatives of the main context. -/
abbrev LawfulMapReduceSearchContextLocal
  (globalSeen : MapReduceGlobalSeen σₕ Shard numShards)
  (visited : MapReduceQueueItem σₕ σ κ → Prop) : Type :=
  Subtype (α := MapReduceSearchContextLocal σ κ σₕ ν T) fun lctx =>
    MapReduceSearchContextLocalInvariants sys globalSeen visited lctx ∧
    ∀ rep : σₕ → Option σ, (∀ c, visited c → rep c.fingerprint = some c.state) → lctx.LogSound sys rep

end Lace
