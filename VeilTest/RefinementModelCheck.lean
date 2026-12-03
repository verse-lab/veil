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
#check_refinement swap refines idle via fun _ => false

/--
error: ❌ Violation: safety_failure (violates: mapped initial state)
  State 0 (via init):
    concrete = true
    abstract = true
-/
#guard_msgs in
#check_refinement compiled (system [true] (fun _ => [])) refines idle via id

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
#check_refinement compiled swap refines (system [false] (fun _ => [true])) via id

#eval do
  let check (c a : Executable Unit Bool Unit Unit ()) (project : Bool → Bool) : IO (CheckResult Bool Unit) := do return (← checkRefinement c a project).val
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
  unless badInit.mismatch == some (Mismatch.initial (l := Unit) true) do
    throw (IO.userError "expected a witness for the bad initial state")
  -- The first edge matches. The missing return edge occurs one level deeper.
  let badStep ← check swap (system [false] (fun _ => [true])) id
  unless badStep.mismatch == some (Mismatch.step true () false) do
    throw (IO.userError "expected the missing return edge")
  unless (← check (system [false] (fun s => if s then [false] else [])) idle id).refines do
    throw (IO.userError "an unreachable edge should have no effect")
  unless (← check (system [] fun s => [!s]) idle id).refines do
    throw (IO.userError "a system with no initial states should refine vacuously")

run_cmd do
  for decl in [``refinementProduct_safe_iff, ``checkRefinement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom in {decl}: {ax}"

end RefinementModelCheck
