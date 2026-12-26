module

public import LaceSpec
import all Veil.Core.Tools.ModelChecker.Concrete.Sequential
import all Veil.Core.Tools.ModelChecker.Concrete.Checker

/-!
A sequential Lace engine that consumes decoded model calls. Neither its
initialization nor its loop needs the Veil transition system. The original
system remains available to reconstruct a counterexample after the search.
-/

@[expose] public section

namespace GenericLace
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec ActionCodegen

structure Initial (σ : Type) where
  assumptions : List Lean.Name
  states : List σ

/-- All lists are ordered. Success positions are used to recover picks, so
even repeated successors must retain their original positions. Assertion
labels and failure states can be recovered during trace replay. -/
structure Row (σ κ : Type) where
  violations : List Lean.Name
  terminating : Bool
  successes : List (κ × σ)
  errors : List Int

structure Callbacks (σ κ : Type) where
  initial : Unit → Initial σ
  expand : σ → Row σ κ

variable {ρ σ κ : Type}

namespace Engine

variable {T : Type → Type} [fp : StateFingerprint σ Nat] [LabelTable κ T]

def start (states : List σ) : SequentialSearchContext σ κ Nat T :=
  let (n, reps, log) := initialLogAndRepresentativesSequential (κ := κ) states
  ⟨BaseSearchContext.initial n, LabelTable.replicate κ default, log, fQueue.ofList reps⟩

/-- The order of stopping conditions belongs to the search configuration. -/
def assess (policy : List EarlyTerminationCondition) (key depth : Nat) (r : Row σ κ) :
    List (Nat × ViolationKind) × Option (EarlyTerminationReason Nat) :=
  let unsafeState := !r.violations.isEmpty
  let deadlock := r.successes.isEmpty && !r.terminating
  let problems : List (Nat × ViolationKind) :=
    (if unsafeState then [(key, .safetyFailure r.violations)] else []) ++
    (if deadlock then [(key, .deadlock)] else []) ++
    r.errors.map (fun err => (key, .assertionFailure err))
  let stop := policy.findSome? fun
    | .foundViolatingState => if unsafeState then some (.foundViolatingState key r.violations) else none
    | .reachedDepthBound n => if depth >= n then some (.reachedDepthBound n) else none
    | .deadlockOccurred => if deadlock then some (.deadlockOccurred key) else none
    | .assertionFailed => r.errors.head?.map fun err => .assertionFailed key err
    | .cancelled => none
  (problems, stop)

def step (policy : List EarlyTerminationCondition) (expand : σ → Row σ κ)
    (ctx : SequentialSearchContext σ κ Nat T) : SequentialSearchContext σ κ Nat T :=
  if ctx.base.hasFinished then ctx else
  match ctx.queue.dequeue? with
  | none => { ctx with base.finished := some .exploredAllReachableStates }
  | some (⟨key, s, depth⟩, tail) =>
    let r := expand s
    let (problems, stop) := assess policy key ctx.base.completedDepth r
    let base : BaseSearchContext σ κ Nat := { ctx.base with
      violatingStates := problems ++ ctx.base.violatingStates
      currentFrontierDepth := if depth > ctx.base.currentFrontierDepth then depth
        else ctx.base.currentFrontierDepth }
    match stop with
    | some reason =>
      { ctx with queue := tail, base := { base with finished := some (.earlyTermination reason) } }
    | none =>
      let base : BaseSearchContext σ κ Nat := { base with statesFound := base.statesFound + r.successes.length }
      SequentialSearchContext.processSuccessors key depth 0 r.successes
        { ctx with base, queue := tail }

def run (policy : List EarlyTerminationCondition) (api : Callbacks σ κ) (fuel : Nat) :
    SequentialSearchContext σ κ Nat T :=
  Nat.repeat (step policy api.expand) fuel (start (api.initial ()).states)

end Engine

variable (m : Model ρ σ κ)

/-- Both initialization and expansion are *after* filtering by state constraints. -/
abbrev system := restrictSystemByStateConstraints m.system m.params m.theoryValue

def reference : Callbacks σ κ where
  initial _ := ⟨m.params.violatedAssumptions m.theoryValue, (system m).initStates⟩
  expand s :=
    let edges := (system m).tr m.theoryValue s
    ⟨violatedInvariantNames m.params m.theoryValue s,
      m.params.terminating.holdsOn m.theoryValue s, edges.successes,
      edges.failures.map (·.error)⟩

/-- A callback can rely on reachability in the constrained system. In
particular, no calls on unused packed keys are required. -/
structure Correct (api : Callbacks σ κ) : Prop where
  initial : api.initial () = (reference m).initial ()
  expand : ∀ s, (system m).reachable s → api.expand s = (reference m).expand s

private theorem assess_eq (s : σ) (key depth : Nat) :
    Engine.assess m.params.earlyTerminationConditions key depth ((reference m).expand s) =
      checkViolationsAndMaybeTerminate m.params m.theoryValue key s depth
        (!((system m).tr m.theoryValue s).successes.isEmpty)
        ((system m).tr m.theoryValue s).failures := by
  simp only [Engine.assess, reference, checkViolationsAndMaybeTerminate,
    List.map_map, List.head?_map, Option.map_map, Function.comp_def, Bool.not_not]
  rfl

section
variable {T : Type → Type} [fp : StateFingerprint σ Nat] [LabelTable κ T]
  {api : Callbacks σ κ} (h : Correct m api)

include h

private theorem step_eq (ctx : SequentialSearchContext σ κ Nat T)
    (inv : SequentialSearchContextInvariants (system m) m.params none ctx) :
    Engine.step m.params.earlyTerminationConditions api.expand ctx =
      Search.advance m.params m.theoryValue ((system m).tr m.theoryValue) ctx := by
  unfold Engine.step Search.advance
  split
  · rfl
  rcases ctx with ⟨base, stats, log, q⟩
  unfold SequentialSearchContext.bfsStep
  dsimp only
  rcases hq : q.dequeue? with _ | ⟨⟨key, s, depth⟩, tail⟩
  · rfl
  have hr := (inv.queue_sound key s ⟨depth, fQueue.mem_of_dequeue _ _ _ hq⟩).1
  dsimp only [SequentialSearchContext.processState, BaseSearchContext.processState]
  rw [h.expand s hr, assess_eq]
  generalize checkViolationsAndMaybeTerminate _ _ _ _ _ _ _ = report
  rcases report with ⟨problems, stop⟩
  cases stop with
  | none => rfl
  | some reason => cases reason <;> rfl

/-- The full context agrees after every amount of fuel, including the FIFO,
counters, violation list, action statistics and the first-discovery log. -/
theorem run_eq (fuel : Nat) :
    Engine.run (fp := fp) (T := T) m.params.earlyTerminationConditions api fuel =
      Search.run (system m) m.params ((system m).tr m.theoryValue) fuel := by
  induction fuel with
  | zero =>
    simp only [Engine.run, Search.run, Nat.repeat, Engine.start, h.initial, reference,
      SequentialSearchContext.initial, fQueue.ofListWithKnownLength_eq_ofList]
  | succ n ih =>
    change Engine.step _ _ (Engine.run _ api n) =
      Search.advance _ _ _ (Search.run _ _ _ n)
    rw [ih]
    exact step_eq m h _ (Search.run_invs (system m) m.params n).1

end

/-- Run the decoded callbacks. On a violation the original Veil model
reconstructs the witness and picks from the retained first-discovery indices. -/
def check (api : Callbacks σ κ) (h : Correct m api) (fuel : Nat) : m.Result :=
  letI := m.fingerprint
  letI := m.labels
  let names := (api.initial ()).assumptions
  if !names.isEmpty then some (.foundViolation default (.assumptionFailure names) none {})
  else
    let ctx := Engine.run (T := m.table) m.params.earlyTerminationConditions api fuel
    if done : ctx.base.finished.isSome then
      have sound : ∃ rep dep, ctx.LogSound (system m) m.params rep dep := by
        dsimp only [ctx]
        rw [run_eq m h]
        exact (Search.run_invs (system m) m.params fuel).2
      some (searchResult (system m)
        (fun _ => (m.picks ()).restrictByStateConstraints m.params m.theoryValue)
        m.params ctx.base (@logLookup κ Nat m.fingerprint.toBEq m.fingerprint.toHashable ctx.log) ctx.log.size
        (sound.elim fun rep h => h.elim fun dep h =>
          ⟨rep, dep, h.log_invs, h.toViolationTerminationSound⟩) done)
    else none

/-- Extensional equality for all models, callback implementations and fuel
values. All backend-specific work is in the two local callback obligations. -/
theorem check_eq (api : Callbacks σ κ) (h : Correct m api) (fuel : Nat) :
    check m api h fuel = m.check fuel := by
  letI := m.fingerprint
  letI := m.labels
  have assumptions := congrArg Initial.assumptions h.initial
  have ctx := run_eq (fp := m.fingerprint) (T := m.table) m h fuel
  unfold check Model.check Search.boundedResult
  simp only [assumptions, ctx]
  rfl

end GenericLace

#print axioms GenericLace.run_eq
#print axioms GenericLace.check_eq
