module

public import Veil
public meta import VeilTest.Performance.ParallelActionProbe

open Lean Elab Command Veil

-- Exercise the rendezvous with a known number of workers, including when
-- this test module itself is built with lean -j1.
run_cmd do
  let probe := r#"module
public import Veil
public meta import VeilTest.Performance.ParallelActionProbe
open scoped VeilTest.ParallelActionProbe
veil module Rendezvous
individual flag : Bool
ghost relation observed := flag = false
set_option veil.deferVCGeneration true
abbrev signalLeft := true
procedure helper { return (signalLeft) }
action independent {
  require (observed)
  flag := true
}
action caller { let b ← helper; flag := b }
def initial : State FieldConcreteType := { flag := false }
#guard (__veil_exec_action% {} {} initial caller) == [.success () { flag := true }]
#guard (__veil_exec_action% {} {} initial independent) == [.success () { flag := true }]
#guard (__veil_exec_action% {} {} { flag := true } independent.ext) == []
-- Recovery commits valid neighbors and numbers their assertions consecutively.
action beforeError { assert flag }
action broken { flag := noSuchValue }
action afterError { assert flag }
run_cmd do
  let env ← Lean.getEnv
  let rows := (← Veil.globalEnv.get).assertions.find
  unless env.contains `Rendezvous.beforeError && env.contains `Rendezvous.afterError &&
      !env.contains `Rendezvous.broken &&
      rows[(1 : Int)]?.any (·.ctx.procedure == `beforeError) &&
      rows[(2 : Int)]?.any (·.ctx.procedure == `afterError) do
    Lean.throwError "incorrect recovery after a failed action"
end Rendezvous
"#
  let result ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["-j4", "--stdin"] } probe
  let errors := result.stdout.splitOn "error:"
  unless result.exitCode == 1 && errors.length == 2 &&
      result.stdout.contains "Error in action broken: Unknown identifier `noSuchValue`" do
    throwError "{result.stdout}{result.stderr}"

veil module ParallelActions

individual flag : Bool
after_init { flag := false }
opaque allowed : Bool → Prop

-- Hide a sibling reference in a macro. Its expansion must use the earlier
-- procedure, including its body-inferred return type.
macro "read_flag%" : term => `($(mkIdent `readFlag))

procedure readFlag { return flag }
action checkedFlag (b : Bool) {
  assert allowed b
  let prev ← read_flag%
  flag := match b, prev with
    | false, true => true
    | true, false => true
    | _, _ => prev
}
action checkedAgain (b : Bool) {
  assert allowed b
  flag := b
}
action failHere { assert false }

def initial : State FieldConcreteType := { flag := false }
#guard match __veil_exec_action% {} {} initial failHere with
  | [.assertionFailure id _] => id == 2
  | _ => false

-- Eager WP generation and downstream matcher equation realization use the
-- worker's auxiliary declarations, compiler metadata, and realization context.
run_cmd liftTermElabM do
  let eqs ← Meta.Match.getEquationsFor `ParallelActions.checkedFlag.do.match_1
  unless eqs.eqnNames.size == 3 do throwError "expected three matcher equations"

run_cmd do
  let mod ← getCurrentModule
  let some a := mod.procedures.find? (·.name == `checkedFlag) | throwError "missing checkedFlag"
  let some b := mod.procedures.find? (·.name == `checkedAgain) | throwError "missing checkedAgain"
  unless a.extraParams.size == 1 && a.extraParams.map (·.name) == b.extraParams.map (·.name) do
    throwError "expected both actions to use the first action's inferred Decidable parameter"
  let rows := (← globalEnv.get).assertions.find
  unless rows[(0 : Int)]?.any (·.ctx.procedure == `checkedFlag) &&
         rows[(1 : Int)]?.any (·.ctx.procedure == `checkedAgain) &&
         rows[(2 : Int)]?.any (·.ctx.procedure == `failHere) do
    throwError "assertion IDs do not identify their source actions"

end ParallelActions

veil module ScopeBoundary
-- The fallback tactic is deliberately unreachable when the preceding WP is visible.
set_option linter.unreachableTactic false
individual flag : Bool
#gen_state

set_option veil.deferVCGeneration true in
action deferred { flag := true }
action eager { flag := false }
def detectView (b : Bool := by first | exact (let _ := @ScopeBoundary.nextAction.ext.wp; true) | exact false) := b
action nextAction { flag := false }
action useDefault { flag := detectView }
action priorToTactic { flag := false }
action examine {
  flag := by first | exact (let _ := @priorToTactic.ext.wp; true) | exact false
}
def initial : State FieldConcreteType := { flag := false }
#guard (__veil_exec_action% {} {} initial examine) == [.success () { flag := true }]
#guard (__veil_exec_action% {} {} initial useDefault) == [.success () { flag := true }]

/-- error: Error in action invalid: Unknown identifier `noSuchValue` -/
#guard_msgs in
action invalid { flag := noSuchValue }
action valid { flag := true }

run_cmd do
  unless (← getEnv).contains `ScopeBoundary.deferred.ext.wp &&
      (← getEnv).contains `ScopeBoundary.eager.ext.wp &&
      (← getEnv).contains `ScopeBoundary.valid do throwError "incorrect command scope"

end ScopeBoundary
