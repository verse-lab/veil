module
public import VeilTest.Regression.ActionFiles.Quantified.State
veil module QuantifiedActions
action clearOne (n : node) {
  require ∀ m, active m
  active n := false
}
end QuantifiedActions
