module
public import VeilTest.Regression.ActionFiles.Review.ScopedProperty
public import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Review.ScopedProperty

-- Assembly brings a higher-priority instance than either one in the property file.
public instance (priority := 2000) : Choice := ⟨false⟩
veil module Counter
action laterPredicate (b : Bool) { enabled := b }
action laterSelect (b : Bool) {
  require b
  enabled := true
}
invariant [unbroken] ¬ broken
#gen_spec
#temporal_check [helper] [uninferable] [chosen] [typedChoice] [inferredChoice] [inferredProof] [nestedChoice] [forwardConstrained] [selected] [forwardArg] [macroChoice] [forward] interpreted {}
prove_temporal_by [inferredProof]
  tintro b h
  tassumption
example (e : Lentil.exec (State FieldConcreteType)) : helper (χ := FieldConcreteType) (⟨⟩ : Theory) e 0 := by
  change True
  trivial
open Lean in
run_meta do
  let some body := (← getConstInfo ``boundedChoice).value? | throwError "expected a proof-side property"
  unless body.getUsedConstants.contains ``AsDeclared.chosenInstance do
    throwError "the bounded conjunction lost the declaration-site instance"
end Counter
