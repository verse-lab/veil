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

/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#model_check interpreted {}
/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#model_check compiled {}

/-- info: ✅ No liveness violation (checked 2 properties, explored 2 product states) -/
#guard_msgs in
#temporal_check [canEnable] [stillUsable] interpreted {}
/-- info: ✅ No liveness violation (checked 2 properties, explored 2 product states) -/
#guard_msgs in
#temporal_check [canEnable] [stillUsable] compiled {}

/--
info: ✅ Satisfying trace found
  State 0 (via init):
    enabled = false
    broken = false
  State 1 (via enable):
    enabled = true
    broken = false
  State 2 (via disable):
    enabled = false
    broken = false
-/
#guard_msgs in
sat trace [roundTrip] {
  enable
  assert enabled
  disable
  assert ¬ enabled
}
#guard_msgs in
unsat trace [cannotStayEnabled] {
  enable
  disable
  assert enabled
}

end Counter
