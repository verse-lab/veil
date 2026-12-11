module

public import Veil

veil module EmptyInvariantVCs

individual flag : Bool
#gen_state

open Veil in
run_cmd do
  let mod ← getCurrentModule
  Verifier.runManager
  mod.generateVCs
  unless (← Verifier.readVCManager).nodes.isEmpty do
    throwError "expected no VCs before declaring any actions"

after_init { flag := false }

open Veil in
run_cmd do
  let mod ← getCurrentModule
  Verifier.runManager
  mod.generateInvariantVCs
  unless (← Verifier.readVCManager).nodes.isEmpty do
    throwError "expected no preservation VCs with an empty invariant list"

-- Extensions may generate the initializer's assertion VC before assembling invariants.
open Lean Elab Command Veil in
run_cmd do
  let mod ← getCurrentModule
  let (assumptions, mod) ← mod.assembleAssumptions
  elabVeilCommand assumptions
  Verifier.runManager
  mod.generateDoesNotThrowVCs
  let mgr ← Verifier.readVCManager
  let #[vc] := mgr.nodes.valuesArray
    | throwError "expected exactly one initializer VC"
  unless vc.name == `initializer_doesNotThrow do
    throwError "expected the initializer's doesNotThrow VC, got {vc.name}"

  let goal ← mod.mkInvariantGoalVC (mkIdent `initializer) (mkIdent `doesNotThrow) .wp
  liftTermElabM do
    unless ← Meta.isDefEq (← vc.toVCStatement.type) (← goal.toVCStatement.type) do
      throwError "the interactive and generated initializer VC types differ"

end EmptyInvariantVCs
