module

public meta import Veil.Frontend.DSL.Module.Util.Basic
public meta import Veil.Frontend.DSL.Module.Util.StateTheory

public meta section

open Lean Parser Elab Command Term

/-! # Per-module infrastructure of parametric actions

An action is elaborated over an abstract monad (`Semantics/Capabilities.lean`). The capabilities
that touch the mutable state are specific to a module: reading the state abstracts each of its
fields, with `State.__veil_abstract` (`StateAbstraction.lean`), and writing a field dispatches on
its label. For the latter, this file generates at `#gen_state` the function
`State.__veil_setField`, which writes one field of a `State χ` through `χ_rep`; it is the `set`
that `Veil.VeilExecM.monadFields` takes. -/

namespace Veil

def stateSetFieldName : Name := stateName ++ mkVeilImplementationDetailName `setField

/-- Whether actions of `mod` can be elaborated parametrically. A child module is a state
component of kind `module`, whose actions would need the capabilities of every nested state;
modules with child modules keep the concrete elaboration. -/
def Module.supportsParametricActions (mod : Module) : Bool :=
  !mod.signature.any (·.kind == .module)

/-- The parametric-action infrastructure of `mod`, as commands. -/
def Module.parametricStateInfrastructure (mod : Module) : CommandElabM (Array Syntax) := do
  let fields := mod.mutableComponents
  let labelT := structureFieldLabelType stateName
  let labelCtor (sc : StateComponent) : Ident :=
    mkIdent (structureFieldLabelTypeName stateName ++ sc.name)
  let some χParam := mod.parameters.find? (·.kind == .fieldConcreteType)
    | throwError "parametric actions: the module has no field representation parameter"
  let some χRepParam := mod.parameters.find? (·.kind == .moduleTypeclass .fieldRepresentation)
    | throwError "parametric actions: the module has no field representation parameter"
  let sortIdents ← mod.uninterpretedParamIdents
  let sortBinders ← (← mod.uninterpretedParamBinders).mapM mkImplicitBinder
  let χBinder ← mkImplicitBinder (← χParam.binder)
  let χRepBinder ← χRepParam.binder
  let toDomain ← `($(fieldLabelToDomain stateName) $sortIdents*)
  let toCodomain ← `($(fieldLabelToCodomain stateName) $sortIdents*)
  let concreteState ← `($stateIdent $fieldConcreteType)
  -- Hygienic binders, which a sort or a parameter of the module with the same name cannot clash with.
  let st := mkIdent (← MonadQuotation.addMacroScope `st)
  let f := mkIdent (← MonadQuotation.addMacroScope `f)
  let pat := mkIdent (← MonadQuotation.addMacroScope `pat)
  let v := mkIdent (← MonadQuotation.addMacroScope `v)
  -- writing a field
  let setBody ← if fields.isEmpty then `(nomatch $f:ident) else do
    let alts ← fields.mapM fun sc =>
      `(Term.matchAltExpr| | $(labelCtor sc):ident, $pat:ident, $v:ident =>
          { $st:ident with $(mkIdent sc.name):ident :=
            ($fieldRepresentation $(labelCtor sc)).$(mkIdent `setSingle) $pat $v ($st).$(mkIdent sc.name) })
    -- NOTE: The types of `pat` and `v` depend on `f`. Listing them here makes their type
    -- refinement explicit in each branch; only `f` determines which branch is selected.
    `(match $f:ident, $pat:ident, $v:ident with $alts:matchAlt*)
  let setCmd ← `(command|
    def $(mkIdent stateSetFieldName) $sortBinders* $χBinder $χRepBinder
        ($f : $labelT) ($pat : $(mkIdent ``FieldUpdatePat) ($toDomain $f))
        ($v : $(mkIdent ``CanonicalField) ($toDomain $f) ($toCodomain $f))
        ($st : $concreteState) : $concreteState :=
      $setBody)
  return #[setCmd]

end Veil
