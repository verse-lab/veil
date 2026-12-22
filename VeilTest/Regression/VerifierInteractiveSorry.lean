module
meta import Veil.Core.Tools.Verifier.TheoremDischarger
meta import Veil.Core.Tools.Verifier.Server

open Lean Elab Command Veil Veil.Verifier

run_cmd do
  runManager
  withVCManager fun ref => do
    for (name, statement) in [(`direct, ← `(False)), (`indirect, ← `(False)),
        (`inferred, ← `(False)), (`completed, ← `(True ∨ ¬True))] do
      let (mgr, _) := (← ref.get).addVC { name, params := #[], statement, metadata := default } {}
      ref.set mgr

namespace Input

/-- warning: declaration uses `sorry` -/
#guard_msgs in
@[veil] public theorem direct : False := by sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
public theorem unfinished : False := by sorry

public theorem anotherHelper : False := unfinished
@[veil] public theorem indirect : False := anotherHelper

-- The theorem itself has no axiom dependencies. Its application to the VC
-- uses an instance supplied by Lean when elaborating the witness.
public class Evidence : Prop where
  proof : False

/-- warning: declaration uses `sorry` -/
#guard_msgs in
public instance incompleteInstance : Evidence := ⟨by sorry⟩
@[veil] public theorem inferred [h : Evidence] : False := h.proof

-- Only `sorryAx` should prevent registration.
public theorem finished : True ∨ ¬True := Classical.em True
@[veil] public theorem completed : True ∨ ¬True := finished

end Input

namespace Exported

run_cmd do
  let mgr ← readVCManager
  for id in [0, 1, 2] do
    let report ← liftCoreM <| mkVCResult mgr id false
    unless report.status == some .error && (mgr.provenWitness? id).isNone do
      throwError "unfinished interactive proof accepted for {report.name}"
  let report ← liftCoreM <| mkVCResult mgr 3 false
  unless report.status == some .proven && !report.proofHasSorry do
    throwError "completed interactive proof rejected"
  addProvenTheoremsInDependencyOrder (fun _ => true)
  let env ← getEnv
  if [`direct, `indirect, `inferred].any (fun n => env.contains (`Exported ++ n)) then
    throwError "exported unfinished proof"
  unless env.contains `Exported.completed && !(← collectAxioms `Exported.completed).contains ``sorryAx do
    throwError "missing or unfinished exported proof"

end Exported
