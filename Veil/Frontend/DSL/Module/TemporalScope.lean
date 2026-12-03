module

public meta import Lean

public meta section
open Lean Meta

namespace Veil

/-- Reuse instance entries from the declaring file's imports, in their original
order. Only the local differences need to travel with a fragment. -/
structure TemporalInstanceScope where
  imports : Array Name
  additions : Array InstanceEntry
  erased : PHashSet Name
  defaults : DefaultInstances
deriving Inhabited

private initialize localScopes : EnvExtension (NameMap (Instances × DefaultInstances)) ← registerEnvExtension (pure {})
private initialize importCache : EnvExtension (NameMap Instances) ← registerEnvExtension (pure {})

def rememberTemporalInstances (key : Name) : CoreM Unit := do
  let instances := instanceExtension.getState (← getEnv)
  modifyEnv fun env => localScopes.modifyState env (·.insert key (instances, defaultInstanceExtension.getState env))

def localTemporalInstances (key : Name) : CoreM (Instances × DefaultInstances) := do
  let some scope := (localScopes.getState (← getEnv)).find? key
    | throwError "missing declaration scope for temporal property `{key}`"
  return scope

private def importedInstances (source : Name) (imports : Array Name) :
    CoreM Instances := do
  if let some instances := (importCache.getState (← getEnv)).find? source then return instances
  let mut instances : Instances := {}
  let env ← getEnv
  for mod in imports do
    let some idx := env.getModuleIdx? mod | throwError "missing temporal property dependency `{mod}`"
    let entries := instanceExtension.ext.getModuleEntries env idx
    for entry in entries do
      if let .global e := entry then instances := addInstanceEntry instances e
  modifyEnv fun env => importCache.modifyState env (·.insert source instances)
  return instances

def exportTemporalInstances (source key : Name) : CoreM TemporalInstanceScope := do
  let (scope, defaults) ← localTemporalInstances key
  let env ← getEnv
  let mut imports := #[]
  for mod in env.header.moduleNames, i in [:env.header.moduleNames.size] do
    unless (instanceExtension.ext.getModuleEntries env i).isEmpty do imports := imports.push mod
  let base ← importedInstances source imports
  -- Tree traversal retains insertion order among overlapping instances with equal priority.
  let additions := scope.discrTree.foldValues (init := #[]) fun acc e => Id.run do
    if let some n := e.globalName? then
      if scope.erased.contains n then return acc
      if let some old := base.instanceNames.find? n then
        if old.val == e.val && old.priority == e.priority && old.keys == e.keys &&
            old.synthOrder == e.synthOrder && old.attrKind == e.attrKind then return acc
    return acc.push e
  return { imports, additions, erased := scope.erased, defaults }

def TemporalInstanceScope.restore (scope : TemporalInstanceScope) (source : Name) : CoreM (Instances × DefaultInstances) := do
  let instances := scope.additions.foldl addInstanceEntry (← importedInstances source scope.imports)
  let instances := scope.erased.toList.foldl Instances.eraseCore instances
  return (instances, scope.defaults)

end Veil
