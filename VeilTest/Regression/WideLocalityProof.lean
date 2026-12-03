module

public import Veil
public meta import Lean

open Lean Elab Command

veil module WideLocalityProof

immutable individual limit : Nat
individual value : Nat

-- A wide record whose locality proof has to rewrite a ghost function.
run_cmd do
  for index in [:80] do
    let field := mkIdent (Name.mkSimple s!"extra{index}")
    elabCommand (← `(command| individual $field : Nat))

#gen_state

ghost function offset : Nat := value + limit

#guard_msgs in
set_option maxHeartbeats 5000 in
invariant [bounded] offset ≤ value + limit

run_cmd do
  let env ← getEnv
  unless env.contains `WideLocalityProof.bounded.instLocalRProp do
    throwError "missing locality instance for bounded"
  unless env.contains `WideLocalityProof.bounded.local_abstract_eq do
    throwError "missing abstract equality for bounded"

end WideLocalityProof
