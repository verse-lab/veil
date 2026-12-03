module
public meta import Veil.Frontend.DSL.Action.Elaborators

public meta section
open Lean Elab Command Veil
namespace Veil.ActionParts

-- Feasibility probe for one state file and action-only contributing files.
inductive Part where
  | state (owner : Name) (mod : Veil.Module)
  | actions (owner stateOwner : Name) (name : Name) (procs : Array ProcedureSpecification)

private def Part.model : Part → Name
  | .state _ mod => mod.name
  | .actions _ _ name _ => name

private def appendPart (parts : NameMap (Array Part)) (p : Part) :=
  parts.insert p.model ((parts.find? p.model).getD #[] |>.push p)

private initialize parts : SimplePersistentEnvExtension Part (NameMap (Array Part)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := appendPart
    addImportedFn := mkStateFromImportedEntries appendPart {}
  }

private def state? (ps : Array Part) : CommandElabM (Option (Name × Veil.Module)) := do
  let states := ps.filterMap fun | .state owner mod => some (owner, mod) | _ => none
  if states.size > 1 then throwError "conflicting state definitions"
  return states[0]?

def restore? (name : Name) : CommandElabM (Option Veil.Module) := do
  let ps := ((parts.getState (← getEnv)).find? name).getD #[]
  let some (origin, schema) ← state? ps | return none
  let mut mod := schema
  for part in ps do
    let .actions _ parent _ procs := part | continue
    unless parent == origin do throwError "incompatible state for {mod.name}"
    for proc in procs do
      let (updated, params) ← liftTermElabM <| mod.canonicalizeExtraParams proc.extraParams
      let proc := { proc with extraParams := params }
      mod ← updated.registerProcedureSpecification proc
      for mode in #[none, some Mode.external] do
        mod := (← mod.registerDerivedActionDefinition proc mode).1
  return some mod

def publish (mod : Veil.Module) : CommandElabM Unit := do
  let env ← getEnv
  let ps := ((parts.getState env).find? mod.name).getD #[]
  if mod.isSpecFinalized || !mod.isStateDefined then return
  let entry ← match ← state? ps with
    | none => pure (Part.state env.mainModule mod)
    | some (origin, _) =>
      let procs := mod.procedures.filter fun p => (env.getModuleIdxFor? (mod.name ++ p.name)).isNone
      pure (Part.actions env.mainModule origin mod.name procs)
  modifyEnv (parts.addEntry · entry)
end Veil.ActionParts
