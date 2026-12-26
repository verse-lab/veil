module

public import Veil

veil module ThreeHundredActions

individual reached : Bool
after_init { reached := false }

-- Keep all 299 other actions disabled so only the final label can reach the violation.
open Lean in
local macro "stay_actions" : command => do
  let cmds ← (Array.range 299).mapM fun i => do
    let name := mkIdent (.mkSimple s!"stay{i}")
    `(command| action $name:ident { require false })
  return ⟨mkNullNode (cmds.map (·.raw))⟩

stay_actions

action finish (value : _root_.Bool) { reached := value }

invariant [unreached] ¬ reached

run_cmd do
  let mod ← Veil.getCurrentModule
  unless mod.actions.size == 300 do throwError "expected 300 actions, got {mod.actions.size}"

#gen_spec

example : ActionTag_IndT.finish.ctorIdx = 299 := rfl

example : (match Label.finish true with | .finish v => v | _ => false) = true := rfl

/--
error: ❌ Violation: safety_failure (violates: unreached)
  State 0 (via init):
    reached = false
  State 1 (via finish(value=true)):
    reached = true
-/
#guard_msgs in
#model_check compiled {} {} (sequential := true)

/--
info: ✅ Satisfying trace found
  State 0 (via init):
    reached = false
  State 1 (via finish(value=true)):
    reached = true
-/
#guard_msgs in
sat trace {
  finish
  assert reached
}

-- The solver must also recover the final action when the query leaves the step open.
/--
info: ✅ Satisfying trace found
  State 0 (via init):
    reached = false
  State 1 (via finish(value=true)):
    reached = true
-/
#guard_msgs in
sat trace {
  any action
  assert reached
}

-- Replay the decoded action and argument in a kernel-checked certificate.
/-- info: Certified: theorem ThreeHundredActions.ic3_unsafe -/
#guard_msgs(info, substring := true) in
#updr (expect := unsafe) certify
#gen_theorems

-- A successful command alone would not detect a certificate using sorryAx.
open Lean in
run_cmd do
  for ax in ← collectAxioms ``ic3_unsafe do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the counterexample certificate: {ax}"

end ThreeHundredActions
