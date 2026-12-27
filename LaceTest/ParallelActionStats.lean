module

public meta import Lace

public meta section

/-!
For each action label, a search counts the post-states that the label generated and the distinct
states that it reached first. Several workers can find the same state in one round. It counts once,
under the label of the last transition of the trace recovered for that state.
-/

open Lace

namespace ParallelActionStats

/-- States are the bitmasks of `nBits` bits, and label `i` sets bit `i`. A state with `d` bits set
has `d` predecessors, so the chunks of a frontier share many successors. -/
abbrev nBits := 8

instance fingerprint : StateFingerprint Nat Nat where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view s := s

/-- The system, with `label i` as the label of setting bit `i`. -/
def sys {κ : Type} (label : Fin nBits → κ) : System Nat κ Empty where
  initStates := [0]
  expand s := ⟨(List.finRange nBits).filterMap fun (i : Fin nBits) =>
    if s.testBit i.val then none else some (label i, s ||| (1 <<< i.val)), []⟩

/-- A table that a frontend supplies for its own labels: a vector with an entry for each of them. -/
instance : LabelTable (Fin nBits) (Vector · nBits) where
  replicate a := Vector.replicate nBits a
  modify label f vec := vec.modify label.val f label.isLt
  zipWith f vec1 vec2 := vec1.zipWith f vec2
  toList vec := (List.finRange nBits).map fun label => (label, vec[label])

def expect (message : String) (cond : Bool) : IO Unit :=
  unless cond do throw (IO.userError message)

/-- Replay the log to check which label first reached each state. The fingerprints here are the
states themselves. Each label generates a post-state from each state without its bit. -/
def check {κ : Type} [BEq κ] (search : String) (label : Fin nBits → κ)
    (stats : List (κ × ActionStat)) (look : LogLookup Nat) : IO Unit := do
  let mut labels := []
  for s in [1:2 ^ nBits] do
    let some (.step _ _ l last) := recoverTrace? (sys label) look s
      | throw (IO.userError s!"{search}: missing trace for state {s}")
    expect s!"{search}: trace for state {s} ends at {last}" (last == s)
    labels := l :: labels
  let mut total := 0
  for i in List.finRange nBits do
    let stat := (stats.lookup (label i)).getD default
    let logged := labels.count (label i)
    expect s!"{search}: label {i} generated {stat.statesGenerated} post-states, not {2 ^ (nBits - 1)}"
      (stat.statesGenerated == 2 ^ (nBits - 1))
    expect s!"{search}: label {i} has {stat.distinctStates} distinct states, but {logged} traces"
      (stat.distinctStates == logged)
    total := total + stat.distinctStates
  expect s!"{search}: {total} distinct states besides the initial one, not {2 ^ nBits - 1}"
    (total == 2 ^ nBits - 1)

def checkSequential {κ : Type} {T : Type → Type} [BEq κ] [LabelTable κ T]
    (label : Fin nBits → κ) : IO Unit := do
  let res ← breadthFirstSearchSequential (fp := fingerprint) (T := T) (monitor := {}) (sys label) 60000
  let sctx := res.val.val
  check "sequential" label (LabelTable.toList (κ := κ) sctx.actionStats)
    (logLookup sctx.log)

def checkParallel {κ : Type} {T : Type → Type} [BEq κ] [LabelTable κ T]
    (label : Fin nBits → κ) (numSubTasks : Nat) : IO Unit := do
  let res ← breadthFirstSearchParallel (fp := fingerprint) (T := T) (monitor := {})
    (Shard := Std.HashMap Nat (LogEntry Nat)) (sys label)
    { numSubTasks, thresholdToParallel := 1 }
  let mctx := res.val.val
  check s!"parallel, {numSubTasks} workers" label
    (LabelTable.toList (κ := κ)
      (LabelTable.zipWith (κ := κ) ActionStat.mk mctx.statesGenerated mctx.distinctStates))
    mctx.globalSeen.get?

-- The statistics of `Fin nBits` labels are in the vector above; those of `Nat` labels are in Lace's
-- own table, a hash map.
#eval do
  checkSequential (κ := Fin nBits) id
  checkSequential (κ := Nat) Fin.val
  for numSubTasks in [1, 2, 3, 4, 8] do
    checkParallel (κ := Fin nBits) id numSubTasks
    checkParallel (κ := Nat) Fin.val numSubTasks

end ParallelActionStats
