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
parallel_actions {
  procedure helper { return parallel_action_rendezvous% 0 }
  action independent {
    require parallel_action_guard% observed
    flag := true
  }
  action caller { let b ← helper; flag := b }
}
def initial : State FieldConcreteType := { flag := false }
#guard (__veil_exec_action% {} {} initial caller) == [.success () { flag := true }]
#guard (__veil_exec_action% {} {} initial independent) == [.success () { flag := true }]
#guard (__veil_exec_action% {} {} { flag := true } independent.ext) == []
end Rendezvous
"#
  let result ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["-j4", "--stdin"] } probe
  unless result.exitCode == 0 do throwError "{result.stdout}{result.stderr}"

veil module ParallelActions

individual flag : Bool
after_init { flag := false }
opaque allowed : Bool → Prop

-- Hide a sibling reference in a macro. Its expansion must use the earlier
-- procedure, including its body-inferred return type.
macro "read_flag%" : term => `($(mkIdent `readFlag))

parallel_actions {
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
}

def initial : State FieldConcreteType := { flag := false }
#guard match __veil_exec_action% {} {} initial failHere with
  | [.assertionFailure id _] => id == 3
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
  unless rows[(1 : Int)]?.any (·.ctx.procedure == `checkedFlag) &&
         rows[(2 : Int)]?.any (·.ctx.procedure == `checkedAgain) &&
         rows[(3 : Int)]?.any (·.ctx.procedure == `failHere) do
    throwError "assertion IDs do not identify their source actions"

end ParallelActions

veil module FailedFirstBlock
individual flag : Bool

-- The block implicitly generates state. Retrying under the same name must
-- succeed after the failed block rolls back both the state and action names.
/-- error: Error in action invalid: Unknown identifier `noSuchValue` -/
#guard_msgs in
parallel_actions {
  action valid { assert flag }
  action invalid { flag := noSuchValue }
}

run_cmd do
  let env ← getEnv
  unless !(env.contains `FailedFirstBlock.valid) && !(env.contains `FailedFirstBlock.invalid) do
    throwError "failed block leaked a declaration"
  if (← globalEnv.get).assertions.find.toArray.any (fun (_, a) => a.ctx.procedure == `valid) then
    throwError "failed block leaked an assertion"

action valid { flag := true }

end FailedFirstBlock
