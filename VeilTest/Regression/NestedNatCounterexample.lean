module

public meta import Veil.Backend.SMT.Model
public meta import VeilTest.Regression.NestedNatCounterexampleHelper

open Lean Veil in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let smtExpr := mkAppN (mkConst ``NestedNatCounterexampleHelper.Gate.mk) #[
      toExpr (0 : Int),
      toExpr false,
      toExpr false,
      toExpr false
    ]
    let expectedType := mkConst ``NestedNatCounterexampleHelper.Gate
    let adapted ← adaptSmtExprType smtExpr expectedType
    let actualType ← Meta.inferType adapted
    unless ← Meta.isDefEq actualType expectedType do
      throwError "nested SMT constructor was not adapted to its expected type"
    let firstField := adapted.getAppArgs[0]!
    unless (← Meta.inferType firstField).isNat do
      throwError "nested Nat field remained encoded as Int"
