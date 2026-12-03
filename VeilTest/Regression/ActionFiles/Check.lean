module
public import VeilTest.Regression.ActionFiles.Properties
meta import VeilTest.Regression.ActionFiles.Properties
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
def initial : State FieldConcreteType := { enabled := false, broken := false }
#guard (__veil_exec_action% {} {} initial enable) == [.success () { enabled := true, broken := false }]
#guard (__veil_exec_action% {} {} { enabled := true, broken := false } disable) == [.success () initial]
def failureIds : Option (Int × Int) := do
  let invalid : State FieldConcreteType := { enabled := false, broken := true }
  let [.assertionFailure left _] := __veil_exec_action% {} {} invalid enable | none
  let [.assertionFailure right _] := __veil_exec_action% {} {} invalid disable | none
  return (left, right)

run_cmd do
  let some (left, right) := failureIds | throwError "expected both actions to fail"
  unless left != right do throwError "sibling actions emitted the same assertion ID"
  let sites ← getAssertions
  for (id, name, file) in [(left, `enable, "Enable.lean"), (right, `disable, "Disable.lean")] do
    let some a := sites[id]? | throwError "missing assertion {id}"
    for wireId in [id, (7 : Int)] do
      let expected := if wireId == id then Json.str (toString id) else toJson wireId
      let violation := toJson (ModelChecker.ViolationKind.assertionFailure wireId)
      let stop := toJson (ModelChecker.EarlyTerminationReason.assertionFailed (0 : Nat) wireId)
      let sources : Std.HashMap AssertionId AssertionSourceInfo := Std.HashMap.ofList [(wireId, a.source)]
      for result in [violation, stop] do
        unless (result.getObjVal? "exception_id").toOption == some expected do
          throwError "incorrect JSON encoding for assertion {wireId}"
        let enriched := enrichJsonWithAssertions result sources
        unless (enriched.getObjVal? "assertion_info").toOption == some (toJson a.source) do
          throwError "lost assertion source while decoding {wireId}"
    unless a.source.procedureName == name && a.source.file.endsWith file && a.source.line == 7 do
      throwError "wrong assertion site {a.source.file}:{a.source.line}"

run_cmd do
  let mod ← getCurrentModule
  unless mod.invariants.size == 3 do throwError "expected two anonymous sibling invariants and unbroken"
  let (actionSites, properties) ← ExecutionWorkflow.getDeclSources mod
  for (name, file) in [("after_init", "State.lean"), ("enable", "Enable.lean"), ("disable", "Disable.lean")] do
    unless actionSites.any (fun a => a.name == name && a.file.endsWith file) do
      throwError "lost source for {name}"
  unless properties.any (fun a => a.name == "unbroken" && a.file.endsWith "Properties.lean") do
    throwError "lost invariant source"
#gen_spec
#check_invariants
end Counter
