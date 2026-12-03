module
public import VeilTest.Regression.ActionFiles.Check
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Disable
meta import VeilTest.Regression.ActionFiles.Properties
meta import VeilTest.Regression.ActionFiles.Check

veil module Counter
#check_invariants
#model_check interpreted {}
#temporal_check [canEnable] [stillUsable] interpreted {}
prove_temporal_by [stillUsable]
  tintro h
  tassumption
end Counter
