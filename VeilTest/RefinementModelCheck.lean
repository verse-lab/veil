module

import Veil
import Veil.Refinement.ModelCheck
meta import Veil.Refinement.ModelCheck

open Lean Elab Command in
run_cmd do
  -- Outside the scope Lean can split the text into its own `#check` and an identifier.
  let parsed := Parser.runParserCategory (← getEnv) `command "#check_refinement c refines a via f"
  if parsed.toOption.any (·.isOfKind ``Veil.checkRefinementCmd) then
    throwError "#check_refinement is visible outside the Veil scope"

open scoped Veil
open Veil.Refinement

namespace RefinementModelCheck

private def system (initial : List Bool) (out : Bool → List Bool) :
    Executable Unit Bool Unit Unit () where
  initStates := initial
  tr _ s := ⟨(out s).map (fun t => ((), t)), []⟩

private def swap := system [false] fun s => [!s]
private def idle := system [false] fun _ => []

/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#check_refinement swap refines idle via { states := fun _ => [false], actions := .stuttering }

/--
error: ❌ Violation: safety_failure (violates: mapped initial state)
  State 0 (via init):
    concrete = true
    abstract = true
-/
#guard_msgs in
#check_refinement compiled (system [true] (fun _ => [])) refines idle via
  { states := fun s => [s], actions := .strong id id }

/--
error: ❌ Violation: safety_failure (violates: mapped step)
  State 0 (via reachable source):
    concrete = true
    abstract = true
  State 1 (via ()):
    concrete = false
    abstract = false
-/
#guard_msgs in
#check_refinement compiled swap refines (system [false] (fun _ => [true])) via
  { states := fun s => [s], actions := .strong id id }

#eval do
  let check (c a : Executable Unit Bool Unit Unit ()) (project : Bool → Bool) : IO (CheckResult Bool Bool Unit) := do
    return (← checkRefinement c a { states := fun s => [project s], actions := .stuttering }).val
  -- The same systems admit a constant refinement map but reject the identity.
  unless (← check swap idle (fun _ => false)).refines do
    throw (IO.userError "stuttering under the constant map should succeed")
  if (← check swap idle id).refines then
    throw (IO.userError "the identity map should fail")
  unless (← check swap swap id).explored == 2 do
    throw (IO.userError "identity on swap should visit two product states")
  -- Both abstract successors are enabled. Any one that matches the image suffices.
  let nondeterministic := system [false] fun _ => [false, true]
  unless (← check swap nondeterministic id).refines do
    throw (IO.userError "the matching abstract successor should suffice")
  -- The second concrete initial state has no abstract initial image.
  let badInit ← check (system [false,true] (fun _ => [])) idle id
  unless badInit.mismatch == some (Mismatch.initial (τ := Bool) (l := Unit) true) do
    throw (IO.userError "expected a witness for the bad initial state")
  -- The first edge matches. The missing return edge occurs one level deeper.
  let badStep ← check swap (system [false] (fun _ => [true])) id
  unless badStep.mismatch == some (Mismatch.step true true () false) do
    throw (IO.userError "expected the missing return edge")
  unless (← check (system [false] (fun s => if s then [false] else [])) idle id).refines do
    throw (IO.userError "an unreachable edge should have no effect")
  unless (← check (system [] fun s => [!s]) idle id).refines do
    throw (IO.userError "a system with no initial states should refine vacuously")

section Labelled

-- 0 is silent. The other numbers distinguish visible observations.
local instance : Veil.CSLib.HasTau Nat := ⟨0⟩

private def graph (out : Nat → List (Nat × Nat)) : Executable Unit Nat Nat Unit () where
  initStates := [0]
  tr _ s := ⟨out s, []⟩

private def edge (label : Nat) (target := 1) :=
  graph fun s => if s == 0 then [(label, target)] else []

-- Identical state graphs with different visible labels must fail.
/--
error: ❌ Violation: safety_failure (violates: mapped step)
  State 0 (via reachable source):
    concrete = 0
    abstract = 0
  State 1 (via 1):
    concrete = 1
    abstract = 1
-/
#guard_msgs in
#check_refinement interpreted (edge 1) refines (edge 2) via
  { states := fun s => [s], actions := .strong id id }

-- A visible label mismatch also fails when the target is saturated.
/--
error: ❌ Violation: safety_failure (violates: mapped step)
  State 0 (via reachable source):
    concrete = 0
    abstract = 0
  State 1 (via 1):
    concrete = 1
    abstract = 1
-/
#guard_msgs in
#check_refinement interpreted (edge 1) refines (edge 2) via
  { states := fun s => [s], actions := .weak id id }

-- Only the endpoints matter in stuttering mode.
/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#check_refinement interpreted (edge 1) refines (edge 2) via
  { states := fun s => [s], actions := .stuttering }

-- Changing only the observation map makes the same pair refine.
/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#check_refinement compiled (edge 1) refines (edge 2) via
  { states := fun s => [s], actions := .strong Nat.succ id }

-- A silent cycle, a visible edge, and a silent suffix. The other branch
-- reaches the same target with a different observation.
private def wrapped := graph fun
  | 0 => [(0,2), (2,1)]
  | 2 => [(0,0), (1,3)]
  | 3 => [(0,1)]
  | _ => []

/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#check_refinement interpreted (edge 1) refines wrapped via
  { states := fun s => [s], actions := .weak id id }

#eval do
  let check (c a : Executable Unit Nat Nat Unit ()) : IO (CheckResult Nat Nat Nat) := do
    return (← checkRefinement c a { states := fun s => [s], actions := .weak id id }).val
  let stop := graph fun _ => []
  if (← check (edge 1 0) stop).refines then
    throw (IO.userError "a visible self-loop cannot stutter")
  unless (← check (edge 1 0) (edge 1 0)).refines do
    throw (IO.userError "a visible self-loop must match itself")
  unless (← check (edge 0 0) stop).refines do
    throw (IO.userError "a silent self-loop can stutter")
  let chain := graph fun | 0 => [(0,2)] | 2 => [(0,1)] | _ => []
  unless (← check (edge 0) chain).refines do
    throw (IO.userError "a silent step may match multiple silent steps")
  if (← check (edge 0) (edge 1)).refines then
    throw (IO.userError "a silent step cannot consume a visible event")
  let twice := graph fun | 0 => [(1,2)] | 2 => [(1,1)] | _ => []
  if (← check (edge 1) twice).refines then
    throw (IO.userError "one visible step cannot consume two visible events")
  let parallel := graph fun | 0 => [(1,1), (2,1)] | _ => []
  unless (← check parallel (edge 1)).mismatch == some (Mismatch.step 0 0 2 1) do
    throw (IO.userError "all concrete labels leading to the same target must be checked")
  unless (← check twice (edge 1 2)).mismatch == some (Mismatch.step 2 2 1 1) do
    throw (IO.userError "expected the unmatched edge from a reachable noninitial state")
  unless (← check stop { stop with initStates := [] }).mismatch == some (Mismatch.initial (l := Nat) (τ := Nat) 0) do
    throw (IO.userError "a missing initial image must fail")

-- A successful pair does not excuse a different listed pair with no match.
-- The failing abstract source is 2 even though only 0 is initial.
/--
error: ❌ Violation: safety_failure (violates: mapped step)
  State 0 (via reachable source):
    concrete = 0
    abstract = 2
  State 1 (via 1):
    concrete = 1
    abstract = 1
-/
#guard_msgs in
#check_refinement interpreted (edge 1) refines (edge 1) via {
  states := fun s => if s == 0 then [0,2] else [1]
  actions := .strong id id
}

-- Only one image must be initial and only one successor must match. The
-- second listed source and target both participate in this simulation.
/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#check_refinement interpreted (edge 1) refines
    (graph fun | 0 => [(1,1)] | 2 => [(1,3)] | _ => []) via {
  states := fun s => if s == 0 then [2,0] else [3,1]
  actions := .strong id id
}

#eval do
  let check (c a : Executable Unit Nat Nat Unit ()) (actions : ActionMap Nat Nat) : IO Bool := do
    return (← checkRefinement c a { states := fun s => [s], actions }).val.refines
  let stop := graph fun _ => []
  if ← check (edge 0 0) stop (.strong id id) then
    throw (IO.userError "strong simulation must match even a silent self-loop")
  if ← check (edge 1) wrapped (.strong id id) then
    throw (IO.userError "strong simulation cannot skip the silent prefix and suffix")
  unless ← check (edge 1) (edge 2) (.strong id Nat.pred) do
    throw (IO.userError "the abstract observation map must be applied")
  let chain := graph fun | 0 => [(1,2)] | 2 => [(2,1)] | _ => []
  if ← check (edge 1) chain .stuttering then
    throw (IO.userError "stuttering permits at most one abstract edge")
  unless ← check (edge 1) chain (.weak (fun _ => 0) (fun _ => 0)) do
    throw (IO.userError "all-silent weak matching permits a longer path")
  if (← checkRefinement (edge 1) (edge 1) {
      states := fun s => if s == 0 then [0] else []
      actions := .strong id id }).val.refines then
    throw (IO.userError "the matching target must belong to the supplied relation")

end Labelled

-- State the specification independently of ActionMap.Simulates and the
-- executable matcher. In particular only the weak target is saturated.
section CommandCertificate

open Veil.CSLib Lean

variable (c a : Executable Unit Nat Nat Unit ()) (images : Nat → List Nat)
    {E : Type} [DecidableEq E] (f g : Nat → E)

private def related (s u : Nat) := c.reachable s ∧ u ∈ images s
private def initialized := ∀ s ∈ c.initStates, ∃ u ∈ a.initStates, related c images s u

example (r : CertifiedResult c a { states := images, actions := .strong f g }) :
    (toJson (CommandResult.completed r)).getObjValD "result" = .str "no_violation_found" ↔
      initialized c a images ∧ LTS.IsSimulation (c.toRelational.toObservedLTS () f)
        (a.toRelational.toObservedLTS () g) (related c images) :=
  (checkRefinementCommand_iff r).1

example [HasTau E] (r : CertifiedResult c a { states := images, actions := .weak f g }) :
    (toJson (CommandResult.completed r)).getObjValD "result" = .str "found_violation" ↔
      ¬ (initialized c a images ∧ LTS.IsSimulation (c.toRelational.toObservedLTS () f)
        (a.toRelational.toObservedLTS () g).saturate (related c images)) :=
  (checkRefinementCommand_iff r).2

example (r : CertifiedResult c a { states := images, actions := .stuttering }) :
    (toJson (CommandResult.completed r)).getObjValD "result" = .str "no_violation_found" ↔
      initialized c a images ∧ LTS.IsSimulation (c.toRelational.stutteringLTS ())
        (a.toRelational.stutteringLTS ()) (related c images) :=
  (checkRefinementCommand_iff r).1

end CommandCertificate

run_cmd do
  for decl in [``refinementProduct_safe_iff, ``checkRefinement, ``ActionMap.prepare,
      ``Veil.Refinement.runCommand, ``checkRefinementCommand_iff, ``checkRefinementCommand_cancelled] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom in {decl}: {ax}"

end RefinementModelCheck
