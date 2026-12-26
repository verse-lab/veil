module

public import Veil.Core.Tools.ModelChecker.Concrete.LaceInput

/-!
Run the generic assembly FIFO with Veil's compiled actions. Fingerprints are
interned as one-based IDs, so the assembly can address a dense marker table
even when the concrete state or its fingerprint is large. The native bridge
is supplied only to the generated executable. It is outside the Kraken proof.
-/

public section

namespace Veil.ModelChecker.Concrete.Assembly

/-- The bridge runs the FIFO on all root IDs in order. The callback computes
one ordered row per expansion. None stops the FIFO at the current vertex.
The answer is the native result word and the success indices in reverse
order, ending with the original root index on failure. -/
abbrev Bridge := Array Nat → (Nat → IO (Option (Array Nat))) → IO (Nat × Array Nat)

variable {ρ σ κ α : Type}

/-- Retain the representative of each pending fingerprint until expansion.
Expanded IDs keep their entry in the index, but release the concrete state. -/
private structure Registry (σ : Type) where
  ids : Std.HashMap Nat Nat := {}
  states : Array (Option σ) := #[]
  generated : Nat := 0
  expanded : Nat := 0
  depth : Nat := 0
  levelEnd : Nat := 0
  cancelled : Bool := false

@[inline] private def intern (fp : σ → Nat) (state : α → σ)
    (xs : List α) (r : Registry σ) : Array Nat × Registry σ := Id.run do
  let mut ids := r.ids
  let mut states := r.states
  let mut row := #[]
  for x in xs do
    let s := state x
    let key := fp s
    if let some i := ids[key]? then
      row := row.push i
    else
      states := states.push (some s)
      ids := ids.insert key states.size
      row := row.push states.size
  return (row, {r with ids, states, generated := r.generated + row.size})

/-- Use exactly the safety, assertion and deadlock precedence of Lace. The
assembly command has no depth bound, so the depth argument is immaterial. -/
private def issue (m : LaceSpec.Model ρ σ κ) (s : σ) (trs : Transitions κ Int σ) :
    Option ViolationKind :=
  letI := m.fingerprint
  match (checkViolationsAndMaybeTerminate m.params m.theoryValue (0 : Nat) s 0
      (!trs.successes.isEmpty) trs.failures).2 with
  | some (.foundViolatingState _ names) => some (.safetyFailure names)
  | some (.assertionFailed _ e) => some (.assertionFailure e)
  | some (.deadlockOccurred _) => some .deadlock
  | _ => none

/-- Follow just the path recorded by the FIFO, in the constrained system.
Picks use the same positions and fingerprint checks as Lace's recovery. -/
private def recover (m : LaceSpec.Model ρ σ κ) (indices : Array Nat) :
    Option (ModelCheckingResult ρ σ κ Nat) :=
  letI := m.fingerprint
  do
    let sys := restrictSystemByStateConstraints m.system m.params m.theoryValue
    let src := (m.picks ()).restrictByStateConstraints m.params m.theoryValue
    let i ← indices.back?
    let path := indices.pop.toList.reverse
    let root ← sys.initStates[i]?
    let mut history : Trace ρ σ κ := ⟨m.theoryValue, root, #[], none⟩
    let mut steps := #[]
    for j in path do
      let (label, next) ← (sys.tr m.theoryValue history.lastState).successes[j]?
      steps := steps.push (picksOfSuccess src history.lastState j (m.fingerprint.view next))
      history := history.push ⟨label, next⟩
    let s := history.lastState
    let trs := sys.tr m.theoryValue s
    let reason ← issue m s trs
    let (withFailure, failed) ← match reason with
      | .assertionFailure e => do
        let failure ← trs.failures.find? (·.error == e)
        pure ({history with failingStep := some ⟨failure.label, failure.state⟩},
          picksOfFailure src s e (m.fingerprint.view failure.state))
      | _ => pure (history, none)
    return .foundViolation (m.fingerprint.view s) reason (some withFailure)
      { initialState := picksOfInit src i (m.fingerprint.view root), steps, failingStep := failed }

/-- Compiled, sequential assembly search. The existing command workflow
provides the native bridge and the normal result display continuation. -/
def findReachableThen (bridge : Bridge) (m : LaceSpec.Model ρ σ κ)
    (_ : Option ParallelConfig) (progressInstanceId : Nat) (cancelToken : IO.CancelToken)
    (finish : ModelCheckingResult ρ σ κ Nat → IO α) : IO α := do
  let assumptions := m.params.violatedAssumptions m.theoryValue
  unless assumptions.isEmpty do
    setViolationFound progressInstanceId
    return ← finish (.foundViolation 0 (.assumptionFailure assumptions) none {})
  if ← shouldStop cancelToken progressInstanceId then return ← finish .cancelled
  let sys := restrictSystemByStateConstraints m.system m.params m.theoryValue
  let (roots, r) := intern m.fingerprint.view id sys.initStates {}
  let registry ← IO.mkRef {r with levelEnd := r.states.size}
  let (code, indices) ← bridge roots fun key => do
    -- Give the callback exclusive ownership while updating both containers.
    let r ← registry.swap {}
    let some (some s) := r.states[key - 1]? | throw (IO.userError "Invalid Lace FIFO entry")
    if r.expanded % 4096 == 0 then
      if ← shouldStop cancelToken progressInstanceId then
        registry.set {r with cancelled := true}
        return none
      updateModelCheckProgress progressInstanceId r.depth r.generated r.states.size
        (r.states.size - r.expanded)
    let trs := sys.tr m.theoryValue s
    if (issue m s trs).isSome then
      setViolationFound progressInstanceId
      return none
    let (row, r) := intern m.fingerprint.view Prod.snd trs.successes
      {r with states := r.states.set! (key - 1) none, expanded := r.expanded + 1}
    registry.set (if r.expanded == r.levelEnd then
        {r with depth := r.depth + 1, levelEnd := r.states.size} else r)
    return some row
  let r ← registry.get
  if r.cancelled then return ← finish .cancelled
  if code == 1 then
    let some result := recover m indices | throw (IO.userError "Invalid Lace discovery path")
    return ← finish result
  unless code == r.states.size + 2 && r.expanded == r.states.size do
    throw (IO.userError "Incomplete Lace assembly search")
  updateModelCheckProgress progressInstanceId (r.depth - 1) r.generated r.states.size 0
  finish (.noViolationFound (code - 2) .exploredAllReachableStates)

end Veil.ModelChecker.Concrete.Assembly
