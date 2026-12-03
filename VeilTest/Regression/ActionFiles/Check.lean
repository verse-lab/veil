module
public import VeilTest.Regression.ActionFiles.Enable
public import VeilTest.Regression.ActionFiles.Disable
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Disable
public meta import Lean
open Lean Elab Command Veil
veil module Counter
run_cmd do
  let names := (← getCurrentModule).actions.map (·.name)
  unless names.size == 2 && names.contains `enable && names.contains `disable do
    throwError "expected enable and disable, got {names}"
def initial : State FieldConcreteType := { enabled := false }
#guard (__veil_exec_action% {} {} initial enable) == [.success () { enabled := true }]
#guard (__veil_exec_action% {} {} { enabled := true } disable) == [.success () initial]
invariant [bool_domain] enabled = true ∨ enabled = false
#gen_spec
#check_invariants
end Counter
