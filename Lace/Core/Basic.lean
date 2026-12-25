module

public import Lace.Core.System
public import Batteries.Lean.HashMap
public meta import Lace.Util.Tactics

@[expose] public section

namespace Lace

/-- A function that maps a full state to a view of the state. -/
class StateView (FullState View : Type) where
  view : FullState → View

class abbrev StateFingerprint (FullState View : Type)
  := BEq View, LawfulBEq View, Hashable View, LawfulHashable View, StateView FullState View

-- NOTE: Without setting these, Lean might get stuck when synthesizing
-- `BEq` or `Hashable` instances in scenarios that are completely irrelevant
-- to `StateFingerprint`
attribute [instance low] StateFingerprint.toBEq StateFingerprint.toLawfulBEq StateFingerprint.toHashable StateFingerprint.toLawfulHashable StateFingerprint.toStateView

instance StateFingerprint.ofHash (σ : Type) [Hashable σ] : StateFingerprint σ UInt64 where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view := hash

/-- The hash as a 63-bit natural number. On 64-bit platforms a `Nat` below 2⁶³ is a tagged scalar,
so storing it in a polymorphic container (the log, the seen set, a queue item) allocates nothing,
whereas a `UInt64` there is a separate heap object. Clearing the top bit keeps the value below 2⁶³,
above which `UInt64.toNat` allocates. It must be the top bit: a state with a single field hashes to
that field's own, unmixed hash (an enum constructor's index, a `Fin`'s value), whose information is
in the low bits, so shifting out the lowest bit would give distinct states the same fingerprint.
(On 32-bit platforms only values below 2³¹ are scalars.) -/
instance StateFingerprint.ofHashNat (σ : Type) [Hashable σ] : StateFingerprint σ Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := (hash s &&& 0x7fffffffffffffff).toNat

structure QueueItem (σₕ σ : Type) where
  fingerprint : σₕ
  state : σ
  depth : Nat
deriving BEq, DecidableEq, Repr

/-- How the search first reached a state, recorded against the state's fingerprint. Trace
recovery re-executes the system along these entries, so they hold positions in `sys.initStates`
and in `Expansion.succs` rather than fingerprints of post-states: the position does not depend on
fingerprints being injective. The label is redundant with the position, but lets a
path be displayed from the log alone. -/
inductive LogEntry (σₕ κ : Type) where
  /-- The state is `sys.initStates[idx]`. -/
  | init (idx : Nat)
  /-- The state is the post-state of `(sys.expand parent).succs[idx]`, a transition labelled
  `label`. -/
  | step (parent : σₕ) (label : κ) (idx : Nat)
deriving Repr, Inhabited

/-- A queue item for the MapReduce checker, without the depth field.
    In MapReduce BFS, all items in the frontier share the same depth,
    tracked externally via `currentFrontierDepth`. The item carries the log entry of its state, so
    that the merge of a BFS round keeps, for each fingerprint, the entry of the very state it
    keeps in the frontier. -/
structure MapReduceQueueItem (σₕ σ κ : Type) where
  fingerprint : σₕ
  state : σ
  entry : LogEntry σₕ κ
deriving Repr

/-- What the search has found with one action label. -/
structure ActionStat where
  /-- The transitions with the label from the states that the search has expanded, one
  per post-state, whether the search had seen it or not. Summed over the labels, this is
  `BaseSearchContext.statesFound` minus the number of initial states. -/
  statesGenerated : Nat
  /-- The states that the search reached first by a transition with the label.
  Each state in the log but the initial ones counts under exactly one label,
  so the sum over the labels is the size of the log minus the number of initial states in it.

  A state reachable by several transitions counts under the label of the one that the order of
  exploration takes first, so the split among the labels differs between the sequential and the
  parallel search, and with the number of workers, though each state still counts once. The
  sequential search counts a state when it logs it; the parallel search counts it in the reduce phase,
  since a worker cannot tell whether another one has found the same state. -/
  distinctStates : Nat
deriving BEq, DecidableEq, Repr, Inhabited

/-- Count a transition with the label, and its post-state as distinct if `distinct?` is set. -/
@[inline]
def ActionStat.increment (distinct? : Bool) (stat : ActionStat) : ActionStat :=
  let ⟨sg, ds⟩ := stat
  if distinct? then ⟨sg.succ, ds.succ⟩ else ⟨sg.succ, ds⟩

/-- A table from the labels of `κ` to values, that is, a total function `κ → α`, stored as a `T α`.
The sequential search keeps its statistics in a table of `ActionStat`s; the parallel search keeps
each of the two counts in a table of `Nat`s, since its workers and its merge count them apart. -/
class LabelTable (κ : Type u) (T : outParam (Type → Type)) where
  /-- The table that maps every label to `a`. -/
  replicate : α → T α
  /-- Apply `f` to the value of `label`. -/
  modify (label : κ) (f : α → α) : T α → T α
  /-- Combine two tables label by label. -/
  zipWith (f : α → β → γ) : T α → T β → T γ
  /-- The labels with their values. A table may leave out the labels that still have the value it
  was replicated from. -/
  toList : T α → List (κ × α)

/-- A table with entries for the labels whose values have been modified, and the value of the
others. -/
structure LabelHashMap (κ : Type u) [BEq κ] [Hashable κ] (α : Type) where
  -- CHECK Do we actually need this `default`?
  default : α
  map : Std.HashMap κ α

/-- The fallback for label types without another instance. -/
instance (priority := low) [BEq κ] [Hashable κ] : LabelTable κ (LabelHashMap κ) where
  replicate a := ⟨a, {}⟩
  -- Use `.alter` to ensure linear usage
  modify label f t := ⟨t.default, t.map.alter label fun a? => some (f (a?.getD t.default))⟩
  zipWith f t1 t2 :=
    let map := t1.map.fold (init := {}) fun map label a =>
      map.insert label (f a (t2.map.getD label t2.default))
    let map := t2.map.fold (init := map) fun map label b =>
      if t1.map.contains label then map else map.insert label (f t1.default b)
    ⟨f t1.default t2.default, map⟩
  toList t := t.map.toList

structure ParallelConfig where
  /-- Number of sub-tasks to split the worklist into. -/
  numSubTasks : Nat := 4
  /-- Threshold of worklist size to start parallel processing.
  If the worklist size is below this threshold, sequential processing
  is used. -/
  thresholdToParallel : Nat := 20
  -- /-- Number of states processed in a batch by each worker. -/
  -- batchSize : Nat := 512
deriving Inhabited, Repr

structure SearchOptions where
  -- TODO Nothing reads this yet. The searches are to handle it.
  /-- The initial states are at depth `0`. `none` means no bound. -/
  maxDepth : Option Nat := none
deriving Repr, Inhabited

/-- Why a search ended. -/
inductive TerminationReason (σₕ ν : Type) where
  /-- Nothing is left to explore. Fingerprint collisions may have hidden some reachable states. -/
  | normal
  | foundViolation (fp : σₕ) (violation : ν)
  | reachedDepthBound (depth : Nat)
  | cancelled
deriving Inhabited, Hashable, BEq, Repr

/-- What the sequential search and the parallel search both keep track of. -/
structure BaseSearchContext (σₕ ν : Type) where
  /-- Have we finished the search? If so, why? -/
  finished           : Option (TerminationReason σₕ ν)
  /-- The depth of the current BFS frontier being processed -/
  currentFrontierDepth : Nat
  /-- Total number of post-states generated (before deduplication) -/
  statesFound : Nat

structure SearchContextInvariants {σ κ σₕ ν : Type}
  [fp : StateFingerprint σ σₕ]
  (sys : System σ κ ν)
  (inQueue : σₕ → σ → Prop)
  (seen : σₕ → Prop) : Prop
where
  queue_sound        : ∀ x st, inQueue x st → sys.reachable st ∧ seen x ∧ x = fp.view st
  /-- Every seen fingerprint comes from a reachable state. Unreachable states may
      share its fingerprint even when the view is injective on reachable states. -/
  visited_sound      : ∀ x, seen x → ∃ st, sys.reachable st ∧ x = fp.view st

namespace BaseSearchContext

variable {σ κ σₕ ν : Type}

@[inline]
def hasFinished (ctx : BaseSearchContext σₕ ν) : Bool := ctx.finished.isSome

/-- The depth up to which ALL states have been fully explored (successors enqueued): the one before
the frontier's, and `0` while the frontier is at depth `0`. -/
@[inline]
def completedDepth (ctx : BaseSearchContext σₕ ν) : Nat := ctx.currentFrontierDepth - 1

/-- The context of a search before any state is processed: the `numInitialStates` initial states
are all it has found. -/
@[inline]
def initial (numInitialStates : Nat) : BaseSearchContext σₕ ν :=
  { finished := none,
    currentFrontierDepth := 0,
    statesFound := numInitialStates }

/-- Process the state with fingerprint `fpSt`, given its expansion: finish at its first violation if
there is any, and otherwise return its successors. -/
def processState (fpSt : σₕ) (ex : Expansion κ σ ν) (ctx : BaseSearchContext σₕ ν) :
    BaseSearchContext σₕ ν × Option (List (κ × σ)) :=
  match ex.violations with
  | v :: _ => ({ ctx with finished := some (.foundViolation fpSt v) }, none)
  | [] => (ctx, some ex.succs)

/-- Merge the outcome and the found states of `ctx2` into `ctx1`, keeping the depth of `ctx1`. -/
def merge (ctx1 ctx2 : BaseSearchContext σₕ ν) : BaseSearchContext σₕ ν :=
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

end Lace
