module
public import VeilTest.Regression.ActionFiles.Review.NotationProperty
public import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Review.NotationProperty
veil module Counter
invariant [unbroken] ¬ broken
#gen_spec
#temporal_check [alwaysTrue] [domain] interpreted {}
end Counter
