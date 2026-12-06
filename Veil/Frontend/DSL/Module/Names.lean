module

public meta import Lean
public meta import Veil.Util.Meta

public meta section
open Lean

namespace Veil

/-- The name used to parametrise the `mode` of the `VeilM` monad. This
is intentionally a non-hygienic name, since we bind it when we
elaborate the syntax expanded by `elabVeilDo`. -/
def veilModeVar : Ident := mkIdent $ mkVeilImplementationDetailName `mode


/-- Name of the generic/environment background theory (i.e. `Reader` monad state)
variable. -/
def environmentTheoryName : Name := `ρ
def environmentTheory : Ident := mkIdent environmentTheoryName
def environmentSubTheoryName : Name := `ρ_sub
def environmentSubTheory : Ident := mkIdent environmentSubTheoryName

/-- Name of the environment state (for the `State` monad) variable. -/
def environmentStateName : Name := `σ
def environmentState : Ident := mkIdent environmentStateName
def environmentSubStateName : Name := `σ_sub
def environmentSubState : Ident := mkIdent environmentSubStateName

def stateName : Name := `State
def stateIdent : Ident := mkIdent stateName
def theoryName : Name := `Theory
def theoryIdent : Ident := mkIdent theoryName

def subStateInstIdent (id : Ident): Ident := mkIdent $ Name.mkSimple s!"{id.getId}_substate"
def environmentSubStateIdent : Ident := subStateInstIdent environmentState

def subReaderInstIdent (id : Ident): Ident := mkIdent $ Name.mkSimple s!"{id.getId}_reader"
def environmentSubReaderIdent : Ident := subReaderInstIdent environmentTheory

def assembledAssumptionsName : Name := `Assumptions
/-- The conjunction of all assumption clauses. -/
def assembledAssumptions : Ident := mkIdent assembledAssumptionsName

def assembledInvariantsName : Name := `Invariants
/-- The conjunction of all `invariant`, `safety`, and `trusted
invariant` clauses. -/
def assembledInvariants : Ident := mkIdent assembledInvariantsName

def assembledSafetiesName : Name := `Safeties
/-- The conjunction of all `safety` clauses. -/
def assembledSafeties : Ident := mkIdent assembledSafetiesName

def labelTypeName : Name := `Label
def labelType : Ident := mkIdent labelTypeName
def labelCasesName : Name := Name.append labelTypeName `cases
def labelCases: Ident := mkIdent labelCasesName

def actionTagTypeName : Name := `ActionTag
def actionTagType : Ident := mkIdent actionTagTypeName
def actionTagLabelEquivName : Name := Name.append actionTagTypeName `label_equiv
def actionTagLabelEquiv : Ident := mkIdent actionTagLabelEquivName

/-- Beyond the runtime's constructor-tag range, the generated label and its
symbolic tag both use the action's position in declaration order. -/
def usesIndexedActionTags (count : Nat) : Bool :=
  count > Lean.maxCtorTag + 1 || count ≥ Lean.maxCtorFields

def symbolicActionTagType (count : Nat) : Ident :=
  if usesIndexedActionTags count then mkIdent ``Nat else actionTagType

def instantiationTypeName : Name := `Instantiation
def instantiationType : Ident := mkIdent instantiationTypeName

def assembledNextActName : Name := `NextAct
def assembledNextAct : Ident := mkIdent assembledNextActName

def assembledNextName : Name := `Next
def assembledNext : Ident := mkIdent assembledNextName

/-- Direct transition relation assembled by case-splitting over action transitions.
This is distinct from `Next`, which is derived via `NextAct`. -/
def assembledNextTrName : Name := `NextTr
def assembledNextTr : Ident := mkIdent assembledNextTrName

/-- Unlabelled TLA action predicate (label becomes `∃`-quantified) assembled from `NextTr`. -/
def assembledNextStepName : Name := `NextStep
def assembledNextStep : Ident := mkIdent assembledNextStepName

def nextActSimplifiedName : Name := `NextAct'
def nextActSimplified : Ident := mkIdent nextActSimplifiedName

def fieldConcreteTypeName : Name := `χ
def fieldConcreteType : Ident := mkIdent fieldConcreteTypeName

def fieldConcreteDispatcherName : Name := `FieldConcreteType
def fieldConcreteDispatcher : Ident := mkIdent fieldConcreteDispatcherName

def fieldAbstractDispatcherName : Name := `FieldAbstractType
def fieldAbstractDispatcher : Ident := mkIdent fieldAbstractDispatcherName

def fieldRepresentationName : Name := `χ_rep
def fieldRepresentation : Ident := mkIdent fieldRepresentationName
def lawfulFieldRepresentationName : Name := `χ_rep_lawful
def lawfulFieldRepresentation : Ident := mkIdent lawfulFieldRepresentationName

def instEnumerationForIteratedProdName : Name := `instEnumerationForIteratedProd
def instEnumerationForIteratedProd : Ident := mkIdent instEnumerationForIteratedProdName

def instEnumerationForIteratedProdAllSomeCheckName : Name := `instEnumerationForIteratedProdAllSomeCheck
def instEnumerationForIteratedProdAllSomeCheck : Ident := mkIdent instEnumerationForIteratedProdAllSomeCheckName

def instFieldRepresentationName : Name := `instFieldRepresentation
def instFieldRepresentation : Ident := mkIdent instFieldRepresentationName

def instLawfulFieldRepresentationName : Name := `instLawfulFieldRepresentation
def instLawfulFieldRepresentation : Ident := mkIdent instLawfulFieldRepresentationName

def instAbstractFieldRepresentationName : Name := `instAbstractFieldRepresentation
def instAbstractFieldRepresentation : Ident := mkIdent instAbstractFieldRepresentationName

def instLawfulAbstractFieldRepresentationName : Name := `instLawfulAbstractFieldRepresentation
def instLawfulAbstractFieldRepresentation : Ident := mkIdent instLawfulAbstractFieldRepresentationName

def instInhabitedStateFieldConcreteTypeName : Name := `instInhabitedStateFieldConcreteType
def instInhabitedStateFieldConcreteType : Ident := mkIdent instInhabitedStateFieldConcreteTypeName

def structureFieldLabelTypeName (base : Name) : Name := base ++ labelTypeName
def structureFieldLabelType (base : Name) : Ident := mkIdent <| structureFieldLabelTypeName base
def fieldLabelToDomainName (base : Name) : Name := structureFieldLabelTypeName base ++ `toDomain
def fieldLabelToDomain (base : Name) : Ident := mkIdent <| fieldLabelToDomainName base
def fieldLabelToCodomainName (base : Name) : Name := structureFieldLabelTypeName base ++ `toCodomain
def fieldLabelToCodomain (base : Name) : Ident := mkIdent <| fieldLabelToCodomainName base
def stateIteEtaFieldsName : Name := stateName ++ `ite_eta_fields

def localRPropTCName : Name := `LocalRProp
def localRPropTC : Ident := mkIdent localRPropTCName
def localTheoryPropTCName : Name := `LocalTheoryProp
def localTheoryPropTC : Ident := mkIdent localTheoryPropTCName

/-- `t_EnumClass` is a type class. -/
def Name.toEnumClass (name : Name) : Name := name.appendAfter "_EnumClass"
def Ident.toEnumClass (id : Ident) : Ident := mkIdent $ Name.toEnumClass id.getId

/-- `t_Enum` is an instance, where `t` is declared as an `enum` type. -/
def Name.toEnumInst (name : Name) : Name := name.appendAfter "_Enum"
def Ident.toEnumInst (id : Ident) : Ident := mkIdent $ Name.toEnumInst id.getId

def Name.toEnumConcreteTypeName (name : Name) : Name := name.appendAfter "_IndT"
def Ident.toEnumConcreteType (id : Ident) : Ident := mkIdent $ Name.toEnumConcreteTypeName id.getId

def enumDistinctName : Name := `distinct
def enumDistinct : Ident := mkIdent enumDistinctName

def enumCompleteName : Name := `complete
def enumComplete : Ident := mkIdent enumCompleteName

def enumerableTransitionSystemName : Name := `enumerableTransitionSystem
def enumerableTransitionSystem : Ident := mkIdent enumerableTransitionSystemName

def pickSourceName : Name := `pickSource
def pickSource : Ident := mkIdent pickSourceName

def assembledInitName : Name := `Init
def assembledInit : Ident := mkIdent assembledInitName

def assembledRTSName : Name := `relationalTransitionSystem
def assembledRTS : Ident := mkIdent assembledRTSName

def exceptionName : Name := mkVeilImplementationDetailName `ex
def exception : Ident := mkIdent exceptionName

/-- Name of the ActionTag_Enum instance binder -/
def actionTagEnumInstName : Name := mkVeilImplementationDetailName `tag
def actionTagEnumInst : Ident := mkIdent actionTagEnumInstName

def symbolicActionTag (count index : Nat) (act : Name) : Term :=
  if usesIndexedActionTags count then ⟨Syntax.mkNatLit index⟩
  else mkIdent (actionTagEnumInstName ++ act)

def transitionWeakeningLemmaName : Name := `_transitionWeakeningLemma
def transitionWeakeningLemma : Ident := mkIdent transitionWeakeningLemmaName

def localMeetsSpecificationIfSuccessfulAssumingName : Name :=
  mkVeilImplementationDetailName `meetsSpecificationIfSuccessfulAssuming_local
def localMeetsSpecificationIfSuccessfulAssuming : Ident :=
  mkIdent localMeetsSpecificationIfSuccessfulAssumingName

def frameTheoremName : Name := mkVeilImplementationDetailName `frame

def localTransitionMeetsSpecificationIfSuccessfulAssumingName : Name :=
  mkVeilImplementationDetailName `transition_meetsSpecificationIfSuccessfulAssuming_local
def localTransitionMeetsSpecificationIfSuccessfulAssuming : Ident :=
  mkIdent localTransitionMeetsSpecificationIfSuccessfulAssumingName

/-- The name under which every statement of a Veil action binds, with a fresh
`get`, the state it executes in (see `Veil.Action.DoElab.openStateAround`).
Each statement's binding shadows the previous one, so the newest binding of
this name in a local context is the current state. -/
def currentStateBindingName : Name := mkVeilImplementationDetailName `state

end Veil
