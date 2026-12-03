module
public import VeilTest.Regression.ActionFiles.Properties
public import VeilTest.Regression.ActionFiles.Review.Shadow
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Properties
meta import VeilTest.Regression.ActionFiles.Review.Shadow
veil module Counter
#gen_spec
#temporal_check [stillUsable] interpreted {}
prove_temporal_by [stillUsable]
  tintro h
  tassumption
end Counter
