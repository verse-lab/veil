module

public meta import Veil.Frontend.DSL.Module.Util.Basic
public meta import Veil.Frontend.DSL.Module.Util.StateTheory
public meta import Veil.Frontend.DSL.Module.Util.StateAbstraction
public meta import Veil.Frontend.DSL.Action.Semantics.Capabilities

public meta section

open Lean Parser Elab Command Term

/-! # Per-module infrastructure of parametric actions

An action is elaborated over an abstract monad (`Semantics/Capabilities.lean`). The capabilities
that touch the mutable state are specific to a module: reading the state abstracts each of its
fields, with `State.__veil_abstract` (`StateAbstraction.lean`), and writing a field dispatches on
its label. For the latter, this file generates at `#gen_state` the function
`State.__veil_setField`, which writes one field of a `State χ` through `χ_rep`.

It also declares the module's two state capabilities at `VeilExecM`, as anonymous instances scoped
to the module's namespace: `Veil.VeilExecM.monadLocal` of `State.__veil_abstract` and
`Veil.VeilExecM.monadFields` of `State.__veil_setField`. Instance synthesis finds them when an
action is instantiated at `VeilExecM` (`Module.parametricInstantiationArgsStx` and
`Module.parametricInstantiationArgsExpr`), at the concrete
environment as at the canonical one.

`State.__veil_abstract` and `State.__veil_setField` are put into `wpSimp`, so that the WP of an
action instantiated at `VeilExecM` reads and writes its fields through `χ_rep`, as the WP of an
action elaborated on the concrete path does. -/

namespace Veil

def stateSetFieldName : Name := stateName ++ mkVeilImplementationDetailName `setField

/-- Whether actions of `mod` can be elaborated parametrically. A child module is a state
component of kind `module`, whose actions would need the capabilities of every nested state;
modules with child modules keep the concrete elaboration. -/
def Module.supportsParametricActions (mod : Module) : Bool :=
  !mod.signature.any (·.kind == .module)

/-- Return the commands for `mod`'s parametric-action state infrastructure.

* Define `State.__veil_setField` to update a field through its representation.
* Add `wpSimp` to `State.__veil_abstract` and `State.__veil_setField`.
* Declare a scoped `MonadLocal` instance for `VeilExecM` using `State.__veil_abstract`.
* Declare a scoped `MonadFields` instance for `VeilExecM` using `State.__veil_setField`. -/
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
  let abstractAttrCmd ← `(command| attribute [$(mkIdent `wpSimp):ident] $(mkIdent stateAbstractName):ident $(mkIdent stateSetFieldName):ident)
  -- The state capabilities at `VeilExecM`. As in `Capabilities.lean`, they are stated for the
  -- monad `VeilExecM` stands for, which does not mention the mode; `χ` is found through the
  -- `IsSubStateOf` instance, whose sub-state is an `outParam`.
  let ρ := mkIdent (← MonadQuotation.addMacroScope `ρ)
  let σ := mkIdent (← MonadQuotation.addMacroScope `σ)
  let envBinder ← `(bracketedBinder| {$ρ $σ : Type})
  let subStateBinder ← `(bracketedBinder| [$(mkIdent ``IsSubStateOf) $concreteState $σ])
  let execMonad ← `($(mkIdent ``ReaderT) $ρ ($(mkIdent ``ExceptT) $(mkIdent ``Int)
    ($(mkIdent ``StateT) $σ $(mkIdent ``DivM))))
  let abstractState ← mod.abstractStateStx
  let localCmd ← `(command|
    scoped instance $sortBinders:bracketedBinder* $envBinder $χBinder $χRepBinder $subStateBinder :
        $(mkIdent ``MonadLocal) $abstractState $execMonad :=
      $(mkIdent ``VeilExecM.monadLocal)
        ($(mkIdent stateAbstractName) ($fieldRepresentation := $fieldRepresentation)))
  let fieldsCmd ← `(command|
    scoped instance $sortBinders:bracketedBinder* $envBinder $χBinder $χRepBinder $subStateBinder :
        $(mkIdent ``MonadFields) $labelT ($toDomain) ($toCodomain) $execMonad :=
      $(mkIdent ``VeilExecM.monadFields)
        ($(mkIdent stateSetFieldName) ($fieldRepresentation := $fieldRepresentation)))
  return #[setCmd, abstractAttrCmd, localCmd, fieldsCmd]

end Veil
