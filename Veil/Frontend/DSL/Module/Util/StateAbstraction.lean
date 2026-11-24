module

public meta import Veil.Frontend.DSL.Module.Util.AbstractState

public meta section

open Lean Parser Elab Command Term

/-! # The abstraction of a module's state, as a definition

At `#gen_state`, every module without child modules gets

  `State.__veil_abstract : State χ → State (FieldAbstractType …)`,

which reads each mutable field of a concrete state through the field representation `χ_rep`.
Its body is a plain constructor whose fields are read as the field views of the concrete path read
them, `(χ_rep .X).get st.X`. A projection of it then reduces to that read, also under extraction's
`dsimp -zeta`, which keeps `let`s: a parametric action's state read leaves such projections
(`VeilMultiExecM.go_getLocal_bind`). It is definitionally equal to `Module.toAbstractStateBodyStx`,
the term that the statements of `wp_local_eq`, `tr_abstract` and the transition weakening lemma
build in place, whose `have`s would block those projections. -/

namespace Veil

def stateAbstractName : Name := stateName ++ mkVeilImplementationDetailName `abstract

/-- The definition of `State.__veil_abstract` for `mod`. It is `none` for a module with child
modules, whose representation of a child's state has not been worked out (parametric actions and
the model checker do not support them either), and for a module without a field representation. -/
def Module.stateAbstractCmd? (mod : Module) : CommandElabM (Option Syntax) := do
  if mod.signature.any (·.kind == .module) then return none
  let some χParam := mod.parameters.find? (·.kind == .fieldConcreteType) | return none
  let some χRepParam := mod.parameters.find? (·.kind == .moduleTypeclass .fieldRepresentation)
    | return none
  let sortBinders ← (← mod.uninterpretedParamBinders).mapM mkImplicitBinder
  let abstractSort ← `($fieldAbstractDispatcher $(← mod.uninterpretedParamIdents)*)
  -- Hygienic, so that no sort, parameter or field of the module can clash with it.
  let st := mkIdent (← MonadQuotation.addMacroScope `st)
  -- The fields of `State` are the mutable components, in this order
  let fields ← mod.mutableComponents.mapM fun (sc : StateComponent) => do
    let label := Lean.mkIdent (structureFieldLabelTypeName stateName ++ sc.name)
    `(($fieldRepresentation $label).$(Lean.mkIdent `get) ($st).$(Lean.mkIdent sc.name))
  `(command|
    def $(mkIdent stateAbstractName) $sortBinders* $(← mkImplicitBinder (← χParam.binder))
        $(← χRepParam.binder) ($st : $stateIdent $fieldConcreteType) : $stateIdent $abstractSort :=
      ⟨$[$fields],*⟩)

end Veil
