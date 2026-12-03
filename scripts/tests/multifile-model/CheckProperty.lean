module
public import VeilTest.Regression.ActionFiles.Review.ScopedProperty
public import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Review.ScopedProperty

veil module Counter
invariant [unbroken] ¬ broken
#gen_spec
#temporal_check [chosen] interpreted {}
end Counter
