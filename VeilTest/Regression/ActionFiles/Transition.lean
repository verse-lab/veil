module

public import VeilTest.Regression.ActionFiles.State

veil module Counter
transition keep { enabled' = enabled ∧ broken' = broken }
end Counter
