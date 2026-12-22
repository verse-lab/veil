module

meta import Veil.Core.Tools.Verifier.Server
meta import Veil.Core.Tools.Verifier.TheoremDischarger

open Lean Elab Command Veil Veil.Verifier

namespace WitnessFallback
public section

-- The value reduces to 1 at every universe. Only instance search fixes u.
@[expose] def one.{u} : Nat := [Type u].length
instance : NeZero one.{0} := ⟨by decide⟩

run_cmd do
  runManager
  withVCManager fun ref => do
    let (mgr, _) := (← ref.get).addVC {
      name := `witness, params := #[], statement := ← `(∀ {_h : NeZero 1}, True), metadata := default } {}
    ref.set mgr

-- @witness checks against the VC but leaves a universe metavariable.
-- The bare name allows Lean to insert the instance above and select u = 0.
@[veil] theorem witness.{u} [NeZero one.{u}] : True := True.intro

run_cmd do
  let mgr ← readVCManager
  let some (_, w) := mgr.provenWitness? 0
    | for (_, r) in mgr._dischargerResults.toList do logInfo m!"{r}"
      throwError "expected the bare theorem name to discharge the VC"
  if w.hasMVar then throwError "witness contains unresolved metavariables"

end
end WitnessFallback
