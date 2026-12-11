module
public import VeilTest.Regression.ActionFiles.Quantified.Clear
public import VeilTest.Regression.ActionFiles.Quantified.Keep
meta import VeilTest.Regression.ActionFiles.Quantified.Clear
meta import VeilTest.Regression.ActionFiles.Quantified.Keep
meta import VeilTest.Regression.ActionFiles.Quantified.State
open Lean Elab Command Veil
veil module QuantifiedActions
run_cmd do
  let #[a, b] := (← getCurrentModule).actions | throwError "expected two actions"
  let lhs := a.extraParams.map (·.name)
  let rhs := b.extraParams.map (·.name)
  unless !lhs.isEmpty && lhs == rhs do throwError "expected shared binders: {lhs}, {rhs}"
invariant [trivial] True
#gen_spec
#check_invariants
/-- info: ✅ No violation (explored 3 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 2 } {} (sequential := true)
end QuantifiedActions
