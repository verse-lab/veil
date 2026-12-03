module

-- Reverse the sibling order used in Check. Both branches reach the same State.
public import VeilTest.Regression.ActionFiles.Disable
public import VeilTest.Regression.ActionFiles.Properties
meta import VeilTest.Regression.ActionFiles.State
meta import VeilTest.Regression.ActionFiles.Disable
meta import VeilTest.Regression.ActionFiles.Enable
meta import VeilTest.Regression.ActionFiles.Properties

veil module Counter
#gen_spec
#check_invariants
#temporal_check [canEnable] interpreted {}
end Counter
