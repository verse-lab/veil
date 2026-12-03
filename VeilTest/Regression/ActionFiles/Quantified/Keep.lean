module
public import VeilTest.Regression.ActionFiles.Quantified.State
veil module QuantifiedActions
action keepOne (n : node) {
  require ∀ m, active m
  active n := true
}
end QuantifiedActions
