module

public import Veil

namespace CounterTypes
public abbrev Limit := Nat
end CounterTypes

veil module SplitParameters
open CounterTypes
param limit : Limit
individual value : Nat
#gen_state
end SplitParameters
