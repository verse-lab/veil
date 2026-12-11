module

public meta import Lean

public meta section
open Lean

namespace Veil

abbrev AssertionId := Int

/-- Location captured in the file that elaborated the assertion. -/
structure AssertionSourceInfo where
  moduleName : Name
  procedureName : Name
  file : String
  line : Nat
  column : Nat
deriving Inhabited, ToJson

structure Assertion where
  id : AssertionId
  source : AssertionSourceInfo
  stx : Syntax
  ordinal : Nat
deriving Inhabited

private initialize assertionExt : SimplePersistentEnvExtension Assertion (Std.HashMap AssertionId Assertion) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s a => s.insert a.id a
    addImportedFn := mkStateFromImportedEntries (fun s a => s.insert a.id a) {}
  }

def getAssertions [Monad m] [MonadEnv m] : m (Std.HashMap AssertionId Assertion) := do
  return assertionExt.getState (← getEnv)

/-- Encode the Lean module name and its local assertion ordinal injectively into the
integer carried by Veil exceptions. Tags distinguish numeric and string name components.
Length-prefixing the UTF-8 bytes makes component boundaries unambiguous. -/
private def assertionId (owner : Name) (ordinal : Nat) : AssertionId := Id.run do
  let rec encode : Name → String
    | .anonymous => ""
    | .str p s => encode p ++ s!"s{s.utf8ByteSize}:{s}"
    | .num p n => encode p ++ s!"n{n}:"
  let bytes := (encode (.num owner ordinal)).toUTF8
  return Int.ofNat (bytes.foldl (fun n b => n * 256 + b.toNat) 1)

def registerAssertionSite [Monad m] [MonadEnv m] [MonadLog m] (model proc : Name)
    (stx : Syntax) : m AssertionId := do
  let env ← getEnv
  -- getEntries contains only this file, newest first. Rolling back elaboration rolls
  -- back this entry and its ordinal together.
  let ordinal := (assertionExt.getEntries env).head?.elim 0 (·.ordinal + 1)
  let id := assertionId env.mainModule ordinal
  let pos := stx.getPos?.map (← getFileMap).toPosition
  let source := { moduleName := model, procedureName := proc, file := ← getFileName,
                  line := pos.elim 0 (·.line), column := pos.elim 0 (·.column) : AssertionSourceInfo }
  modifyEnv (assertionExt.addEntry · { id, source, stx, ordinal })
  return id

end Veil
