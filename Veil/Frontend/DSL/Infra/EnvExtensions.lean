module

public meta import Lean
public meta import Veil.Base
public meta import Veil.Frontend.DSL.Module.Representation
public meta import Veil.Frontend.DSL.Infra.Assertions
-- Not needed for compilation, but re-exported
public meta import Veil.Util.EnvExtensions

public meta section
open Lean

namespace Veil

structure LocalEnvironment where
  /-- Baseline for recording only declarations contributed by this opening. -/
  openedFragment? : Option Module := none
  currentModule : Option Module
  /-- The opening identifier and its Lean scope depth, for matching `end`. -/
  moduleScope? : Option (Ident × Nat) := none
deriving Inhabited

structure GlobalEnvironment where
  modules : Std.HashMap Name Module
deriving Inhabited

def GlobalEnvironment.containsModule (genv : GlobalEnvironment) (name : Name) : Bool :=
  genv.modules.contains name

initialize localEnv : SimpleScopedEnvExtension LocalEnvironment LocalEnvironment ←
  registerSimpleScopedEnvExtension {
    initial := { currentModule := none}
    addEntry := fun _ s' => s'
  }

initialize globalEnv : SimpleScopedEnvExtension GlobalEnvironment GlobalEnvironment ←
  registerSimpleScopedEnvExtension {
    initial := default
    addEntry := fun _ s' => s'
  }

def localEnv.modifyModule [Monad m] [MonadEnv m] (f : Option Module → Module) : m Unit :=
  localEnv.modify (fun s => { s with currentModule := f s.currentModule })

def getCurrentModule [Monad m] [MonadEnv m] [MonadError m] (errMsg : MessageData := m!"getCurrentModule called outside of a module") : m Module := do
  if let some mod := (← localEnv.get).currentModule then
    return mod
  else
    throwError errMsg

/-- Siblings can independently generate the same default name (`inv_0`, etc.).
Keep single-file spellings and qualify anonymous declarations in extensions. -/
def fragmentDefaultName [Monad m] [MonadEnv m] (name : Name) : m Name := do
  if (← localEnv.get).openedFragment?.isSome then return (← getEnv).mainModule ++ name
  return name

/-- The role of a binder of `Module.instantiationTemplate`. -/
inductive InstantiationBinder where
  /-- A parameter set by the field of `Instantiation` of this name. -/
  | field (name : Name)
  /-- An `instantiate` constraint. -/
  | constraint
  /-- An auto-generated assumption about a sort, which the constraints may mention. -/
  | sortAssumption
deriving Inhabited

/-- The DSL description and declaration-time context needed to verify a finalized spec in
another Lean file. The verifier manager and discharger tasks belong to the importing file. -/
structure FinalizedSpec where
  definingModule : Name
  fragmentCount : Nat
  mod : Module

private initialize finalizedSpecExt :
    SimplePersistentEnvExtension FinalizedSpec (NameMap FinalizedSpec) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s spec => s.insert spec.mod.name spec
    addImportedFn := mkStateFromImportedEntries (fun s spec => s.insert spec.mod.name spec) {}
  }

def getFinalizedSpec? [Monad m] [MonadEnv m] (name : Name) : m (Option FinalizedSpec) := do
  return (finalizedSpecExt.getState (← getEnv)).find? name

def saveFinalizedSpec (mod : Module) (fragmentCount : Nat) : Elab.Command.CommandElabM Unit := do
  let entry : FinalizedSpec := { mod, fragmentCount, definingModule := (← getEnv).mainModule }
  modifyEnv (finalizedSpecExt.addEntry · entry)

/-- What checking a module takes, without the module itself. `#gen_executable` records it, so
that `#mc_config` can build its model checker in the files importing the one declaring it. -/
structure ExecutableModule where
  name : Name
  /-- The fields of `Instantiation` that set the sorts and parameters, in the order that the
  definitions of the module take them -/
  instantiationFields : Array Name
  /-- `Module.instantiationTemplate`, elaborated where the module is declared. It is missing if
  it was not closed. -/
  instantiationTemplate : Option (Expr × Array InstantiationBinder)
  assumptions : Array Name
  /-- The invariants and safety properties -/
  invariants : Array Name
  terminations : Array Name
  stateConstraints : Array Name
  /-- The constructor names of the actions' displayed labels, without arguments, e.g. `send`. -/
  actionLabels : Array String
  /-- Where the actions are, by the names that traces give them, e.g. `send` and `after_init` -/
  actionSources : Array DeclSource
  /-- Where the properties are, e.g. the invariants, by the names that violations give them -/
  propertySources : Array DeclSource
deriving Inhabited

initialize executableModuleExt :
    SimplePersistentEnvExtension ExecutableModule (Std.HashMap Name ExecutableModule) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s em => s.insert em.name em
    addImportedFn := fun ems =>
      ems.foldl (init := {}) fun s ems => ems.foldl (init := s) fun s em => s.insert em.name em
  }

/-- What checking module `name` takes, if its executable definitions were generated in this file
or in an imported one. -/
def getExecutableModule? [Monad m] [MonadEnv m] (name : Name) : m (Option ExecutableModule) :=
  return (executableModuleExt.getState (← getEnv))[name]?

section DevelopingTools

open Lean Meta Elab Command in
elab "veil_set_option " o:ident v:term : command => do
  let lenv ← localEnv.get
  let some mod := lenv.currentModule | throwError s!"Not in a module"
  let v ← liftTermElabM <| Term.elabTerm v (mkConst ``Bool)
  let b := if v == mkConst ``Bool.true then true else false
  match o.getId with
  | `useLocalRPropTC => localEnv.modifyModule (fun _ => { mod with _useLocalRPropTC := b })
  | _ => throwError s!"Unsupported option {o}"

end DevelopingTools

end Veil
