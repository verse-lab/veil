module

public import VeilTest.Regression.ActionFiles.ParameterState

veil module SplitParameters
after_init { value := limit }
action reset { value := limit }
invariant [atLimit] value = limit
#gen_spec
#check_invariants
end SplitParameters
