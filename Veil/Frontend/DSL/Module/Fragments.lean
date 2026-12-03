module

public meta import Veil.Frontend.DSL.Action.Elaborators

public meta section
open Lean Elab Command

namespace Veil.ModuleFragments

/-- Names and signatures only. Lean imports the definitions themselves. Carry the
actual derived definitions, including ghosts, rather than recreating what an action
elaborator might have generated. -/
private structure Declarations where
  procedures : Array ProcedureSpecification
  assertions : Array StateAssertion
  temporalProperties : Array TemporalProperty
  derived : Array DerivedDefinition

private inductive Fragment where
  | schema (mod : Module)
  | declarations (added : Declarations)

private abbrev Entry := Name × Fragment

private def insert (s : NameMap (Array Fragment)) (e : Entry) :=
  s.insert e.1 ((s.find? e.1).getD #[] |>.push e.2)

private initialize fragments : SimplePersistentEnvExtension Entry (NameMap (Array Fragment)) ←
  registerSimplePersistentEnvExtension { addEntryFn := insert, addImportedFn := mkStateFromImportedEntries insert {} }

/-- Use the same registration operations as the DSL commands. Canonicalization
has to run against the combined module: independent files can supply definitionally
equal instance binders under different names. -/
private def Declarations.apply (ds : Declarations) (mod : Module) : CommandElabM Module := do
  let mut mod := mod
  for p in ds.procedures do
    let (m, extraParams) ← liftTermElabM <| mod.canonicalizeExtraParams p.extraParams
    mod ← m.registerProcedureSpecification { p with extraParams }
  for a in ds.assertions do
    let (m, extraParams) ← liftTermElabM <| mod.canonicalizeExtraParams a.extraParams
    mod ← m.registerAssertion { a with extraParams }
  for tp in ds.temporalProperties do
    mod ← mod.registerTemporalProperty tp
  for d in ds.derived do
    let (m, extraParams) ← liftTermElabM <| mod.canonicalizeExtraParams d.extraParams
    mod ← m.registerDerivedDefinition { d with extraParams }
  return mod

/-- All fragments used to finalize a model are transitively imported with it. An
increase means the importer introduced declarations outside that finalized model. -/
def count (name : Name) : CommandElabM Nat := do
  return ((fragments.getState (← getEnv)).find? name).elim 0 (·.size)

def restore? (name : Name) : CommandElabM (Option Module) := do
  let some entries := (fragments.getState (← getEnv)).find? name | return none
  let schemas := entries.filterMap fun | .schema m => some m | _ => none
  let #[schema] := schemas | throwError "expected one shared state definition for Veil module `{name}`"
  let mut mod := schema
  for entry in entries do
    if let .declarations ds := entry then mod ← ds.apply mod
  return some mod

/-- Save only the declarations added since opening this fragment. This includes
pending temporal formulas, which have no Lean constant until the action labels
and transition system are available at finalization. -/
def publish (mod : Module) : CommandElabM Unit := do
  let exportProperty (tp : TemporalProperty) : CommandElabM TemporalProperty := do
    let scope ← liftCoreM <| exportTemporalInstances tp.declaringModule (mod.name ++ tp.name)
    return { tp with instanceScope? := some scope }
  let fragment ← match (← localEnv.get).openedFragment? with
    | none => pure (.schema { mod with temporalProperties := ← mod.temporalProperties.mapM exportProperty } : Fragment)
    | some base => do
      let ds : Declarations := {
        procedures := mod.procedures.extract base.procedures.size mod.procedures.size
        assertions := mod.assertions.extract base.assertions.size mod.assertions.size
        temporalProperties := ← (mod.temporalProperties.extract base.temporalProperties.size mod.temporalProperties.size).mapM exportProperty
        derived := mod._derivedDefinitions.valuesArray.filter (!base._declarations.contains ·.name) }
      if ds.procedures.isEmpty && ds.assertions.isEmpty && ds.temporalProperties.isEmpty && ds.derived.isEmpty then return
      pure (.declarations ds)
  modifyEnv (fragments.addEntry · (mod.name, fragment))

end Veil.ModuleFragments
