module
public import VeilTest.Regression.ActionFiles.State
veil module Counter
action probe {
  assert ¬ broken
  assert enabled
}
open Lean Elab Command Veil Veil.ModelChecker in
run_cmd do
  let sites := (← getAssertions).valuesArray.filter (·.source.procedureName == `probe)
  let #[a,b] := sites | throwError "expected two assertion sites"
  unless a.id != b.id do throwError "IDs should be distinct inside Lean"
  let failures := #[ViolationKind.assertionFailure a.id, ViolationKind.assertionFailure b.id]
  logInfo <| (toJson failures).compress
end Counter
