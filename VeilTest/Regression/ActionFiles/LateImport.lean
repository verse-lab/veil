module

public import VeilTest.Regression.ActionFiles.Check
public import VeilTest.Regression.ActionFiles.Transition

/-- error: additional declarations for finalized module `Counter`; import their files before running #gen_spec in `VeilTest.Regression.ActionFiles.Check` -/
#guard_msgs in
veil module Counter
