module

public import Veil

veil module TransitionAbstractParameterNames

-- These parameters share names with the generated proof's abstract values.
param ar : Nat
param as₀ : Nat
param as₁ : Nat
individual flag : Bool

after_init { flag := false }
action step { flag := ar + as₀ == as₁ }
invariant flag ∨ ¬ flag

#guard_msgs in
#gen_spec

open Lean in
run_cmd do
  discard <| getConstInfo ``TransitionAbstractParameterNames.Next.tr_abstract

end TransitionAbstractParameterNames
