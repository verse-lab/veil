module
public import VeilTest.Regression.ActionFiles.Check
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Disable
meta import VeilTest.Regression.ActionFiles.Check

veil module Counter
#check_invariants
#model_check interpreted {}
end Counter
