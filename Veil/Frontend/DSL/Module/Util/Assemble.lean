module

public meta import Veil.Frontend.DSL.Module.Util.LocalRProp
public meta import Veil.Core.Tools.ModelChecker.TransitionSystem

public meta section

open Lean Parser Elab Command Term Meta Tactic

namespace Veil

-- Definitions introduced through `addVeilDefinition` should behave like
-- ordinary `abbrev`s in all the places where Veil later inspects or executes
-- them. `reducible` makes meta-level reduction/typeclass search unfold these
-- wrappers at reducible transparency, while `inline` makes the compiler and
-- native evaluator expose the same body. We need both because these paths do
-- not consult exactly the same reducibility mechanism.
private def veilAbbrevAttrs : Array Attribute := #[{name := `reducible}, {name := `inline}]

private def cleanupVeilDefinitionExpr (e : Expr) : TermElabM Expr := do
  -- `addVeilDefinition` installs expressions directly, bypassing Lean's
  -- ordinary declaration elaboration pipeline. Run the same `let`-to-`have`
  -- cleanup that `def`/`abbrev` values receive there before adding assertion
  -- and ghost definitions to the environment.
  Meta.letToHave e

/-! ## Assertion Definition -/

/-- Register the assertion and add its Lean definition, including any optional
`Decidable` instances extracted during elaboration. -/
def Module.defineAssertion (mod : Module) (base : StateAssertion) : CommandElabM Module := do
  mod.throwIfAlreadyDeclared base.name
  let justTheory := match base.kind with | .assumption => true | _ => false
  -- NOTE(SUBTLE): we do something counter-intuitive here. Making the `ρ` and `σ`
  -- arguments implicit ensures that whenever the default values for `thstBinders`
  -- are evaluated (i.e. not provided explicitly), the assertion is forced to be
  -- evaluated with `ρ := Theory` and `σ := State`. This makes it possible to do
  -- things like `assert invariant` in action without having to provide any
  -- explicit arguments.
  let veilTerm ← liftTermElabM $ mod.mkVeilTerm base.name base.declarationKind (params := .none) base.term (some $ ← `(term| Prop)) (justTheory := justTheory) (quantifyCapitals := true)
  let (mod, extraParams) ← liftTermElabM $ mod.canonicalizeExtraParams veilTerm.extraParams
  let mut mod ← mod.registerAssertion { base with extraParams := extraParams }
  let attrs : Array Attribute := #[{name := `invSimp}, {name := `nextSimp}] ++ veilAbbrevAttrs
  let expr ← liftTermElabM <| cleanupVeilDefinitionExpr veilTerm.expr
  let _ ← liftTermElabM <| addVeilDefinition base.name expr (red := .abbrev) (attr := attrs)
  if mod._useLocalRPropTC then liftTermElabM do
    if base.kind matches .assumption then
      mod.proveLocalityForTheoryPredicate base.name base.userSyntax (some veilTerm.expr)
      mod.tryDefineLocalAbstractEqForTheoryPredicate base.name base.userSyntax
    else if (base.kind matches .invariant) || (base.kind matches .safety) then
      mod.proveLocalityForStatePredicate base.name base.userSyntax (some veilTerm.expr)
      mod.tryDefineLocalAbstractEqForStatePredicate base.name base.userSyntax
  return mod

/-! ## Derived Definition Management -/

def Module.registerDerivedDefinition [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) (ddef : DerivedDefinition) : m Module := do
  mod.throwIfAlreadyDeclared ddef.name
  return { mod with _declarations := mod._declarations.insert ddef.name ddef.declarationKind, _derivedDefinitions := mod._derivedDefinitions.insert ddef.name ddef }

def Module.defineGhostDefinition (mod : Module) (name : Name) (params : Option (TSyntax `Lean.explicitBinders)) (term : Term) (justTheory : Bool := false)
  (isRelation : Bool := true) (retType : Option Term := none) : CommandElabM Module := do
  mod.throwIfAlreadyDeclared name
  let ddKind : DerivedDefinitionKind := if justTheory then .theoryGhost isRelation else .ghost isRelation
  let kind? : DeclarationKind := .derivedDefinition ddKind (Std.HashSet.emptyWithCapacity 0)
  let motiveType ← if isRelation then pure (some $ ← `(term| Prop)) else
    match retType with
    | some ty => pure (some ty)
    | none => pure none
  let veilTerm ← liftTermElabM $ mod.mkVeilTerm name kind? params term motiveType (justTheory := justTheory) (quantifyCapitals := isRelation)
  let (mod, extraParams) ← liftTermElabM $ mod.canonicalizeExtraParams veilTerm.extraParams
  let thstParams ← veilTerm.thstBinders.mapIdxM fun i x => do
    -- TODO This is bad, but should be working now
    let p ← bracketedBinderToParameter x name
    match i with
    | 0 => pure { p with kind := .theoryArg }
    | 1 => pure { p with kind := .stateArg }
    | _ => pure p
  let params := (← explicitBindersToParameters params name) ++ thstParams
  -- FIXME: for the following line, we implicitly assume that this is the order in
  -- which binders get generated for the definition. We should instead first
  -- create a definition without `stx`, use the relevant functions to get the
  -- binders, and then create the syntax.
  -- See NOTE(SUBTLE).
  let attrs : Array Attribute := if isRelation
    then (if justTheory then #[{name := `invSimp}] else #[]) ++ #[{name := `ghostRelSimp}, {name := `nextSimp}] ++ veilAbbrevAttrs
    else #[]
  let expr ← liftTermElabM <| cleanupVeilDefinitionExpr veilTerm.expr
  let _ ← liftTermElabM <| addVeilDefinition name expr (red := .abbrev) (attr := attrs)
  let ddef : DerivedDefinition := { name := name, kind := ddKind, params := params, extraParams := extraParams, derivedFrom := Std.HashSet.emptyWithCapacity 0, stx := .none }
  let mod ← mod.registerDerivedDefinition ddef
  if mod._useLocalRPropTC then
    liftTermElabM do
      let ref ← getRef
      if justTheory then
        mod.proveLocalityForTheoryPredicate name ref (some veilTerm.expr)
        mod.tryDefineLocalAbstractEqForTheoryPredicate name ref
      else
        mod.proveLocalityForStatePredicate name ref (some veilTerm.expr)
        mod.tryDefineLocalAbstractEqForStatePredicate name ref
  return mod

/-! ## Assertion Assembly (Private) -/

private def Module.assembleAssertions [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) (kind : DerivedDefinitionKind) (assembledName : Name) (specificBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (onlySafety : Bool := false) : m (Command × Module) := do
  mod.throwIfAlreadyDeclared assembledName
  let assertions ← match kind with
    | .assumptionLike => pure mod.assumptions
    | .invariantLike => pure (if onlySafety then mod.safeties else mod.invariants)
    | _ => throwError s!"[Module.assembleAssertions] invalid kind: {repr kind}"
  let conjunctsSet := Std.HashSet.ofArray $ assertions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition kind conjunctsSet)
  let specificArgs ← bracketedBindersToTerms specificBinders
  let apps ← assertions.mapM (fun a => do
    let (params, _) ← mod.declarationAllParams a.name a.declarationKind
    let args ← params.mapM (·.arg)
    `(term| @$(mkIdent a.name):ident $args* $specificArgs*))
  let body ← repeatedAnd apps
  let binders ← (baseParams ++ extraParams).mapM (·.binder)
  -- The `reducible` is needed such that we can apply lemmas like
  -- `triple_strengthen_postcondition` without unfolding the definition of
  -- `Invariants`. Note that for this to work, the definition must return
  -- `Prop` rather than `Bool`. TODO: a Bool-specific weakening?
  let attrs ← #[`derivedInvSimp, `invSimp, `nextSimp, `reducible].mapM (fun attr => `(attrInstance| $(Lean.mkIdent attr):ident))
  let cmd ← `(command|@[$attrs,*] def $(mkIdent assembledName) $[$(binders)]* $specificBinders* : Prop := $body)
  let derivedDef : DerivedDefinition := { name := assembledName, kind := kind, params := #[], extraParams := extraParams, derivedFrom := conjunctsSet, stx := cmd }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (cmd, mod)

/-! ## Public Assembly Methods -/

/-- Syntax for the conjunction of all `invariant`, `safety`, and
`trusted invariant` clauses. This modifies the `Module` to record which
parameters are necessary for this definition. -/
def Module.assembleInvariants [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Command × Module) := do
  let binders := #[← `(bracketedBinder| ($(mkIdent `rd) : $environmentTheory)), ← `(bracketedBinder| ($(mkIdent `st) : $environmentState))]
  mod.assembleAssertions .invariantLike assembledInvariantsName binders

def Module.assembleAssumptions [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Command × Module) := do
  let binders := #[← `(bracketedBinder| ($(mkIdent `rd) : $environmentTheory))]
  mod.assembleAssertions .assumptionLike assembledAssumptionsName binders

def Module.assembleSafeties [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Command × Module) := do
  let binders := #[← `(bracketedBinder| ($(mkIdent `rd) : $environmentTheory)), ← `(bracketedBinder| ($(mkIdent `st) : $environmentState))]
  mod.assembleAssertions .invariantLike assembledSafetiesName binders (onlySafety := true)

/-! ## Label Type Utilities -/

def Module.labelTypeStx [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m Term := do
  `(term|$labelType $(← mod.uninterpretedParamIdents)*)

/-! ## Label Assembly (Private) -/

private def Module.assembleLabelDef [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Command × Module) := do
  mod.throwIfAlreadyDeclared labelTypeName
  let labelT ← mod.labelTypeStx
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let ctors ← mod.actions.mapM (fun a => do
    `(Command.ctor| | $(mkIdent a.name):ident $(← a.binders)* : $labelT ))
  let labelDef ← do
    let instances := #[``DecidableEq,``Repr, ``ToJson, ``Veil.Display, ``Hashable, ``Veil.Enumeration, ``Veil.FinEncodableInjOnly].map Lean.mkIdent
    if ctors.isEmpty then
      `(inductive $labelType $(← mod.uninterpretedParamBinders)* where $[$ctors]* deriving $[$instances:ident],*)
    else
      let instances := instances ++ #[``Inhabited, ``Nonempty].map Lean.mkIdent
      `(inductive $labelType $(← mod.uninterpretedParamBinders)* where $[$ctors]* deriving $[$instances:ident],*)
  let derivedDef : DerivedDefinition := { name := labelTypeName, kind := .stateLike, params := #[], extraParams := #[], derivedFrom := actionNames, stx := labelDef }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (labelDef, mod)

/-- Build the `Label.casesOn` branches directly to avoid proof search on wide action lists.
`wrapDisjunct` adds one `Or.inr` for each earlier action. For `A ∨ B ∨ C`, the branch for
`B` returns `Or.inr (Or.inl p)` and the branch for `C` returns `Or.inr (Or.inr p)`. -/
private def labelCasesForwardBranches [Monad m] [MonadQuotation m] (h : Ident)
    (wrapDisjunct : Term → m Term) : List ProcedureSpecification → m (List Term)
  | [] => pure []
  | act :: rest => do
    let args ← act.params.mapM fun p => mkFreshIdent p.userSyntax
    let witness ← args.foldrM (init := (h : Term)) fun arg proof =>
      `(term| Exists.intro $arg $proof)
    let here ← if rest.isEmpty then pure witness else `(term| Or.inl $witness)
    let branch ← `(term| fun $args:ident* $h => $(← wrapDisjunct here))
    let later ← labelCasesForwardBranches h (fun p => do wrapDisjunct (← `(term| Or.inr $p))) rest
    return branch :: later

private def Module.assembleLabelCasesLemma [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Command × Module) := do
  mod.throwIfAlreadyDeclared labelCasesName
  let P := mkIdent `P
  let labelT ← mod.labelTypeStx
  let actions := mod.actions
  let disjuncts ← actions.mapM fun act => do
    let constructor := Lean.mkIdent $ labelTypeName ++ act.name
    match act.params with
    | #[] => `(term| $P ($constructor))
    | params =>
      let binders ← parametersToExplicitBinders params
      `(term| (∃ $binders, $P ($constructor $(← explicitBindersToTerms binders)*)))
  let label := mkIdent `label
  let h := mkIdent `h
  let disjunction ← repeatedOr disjuncts
  let casesOn := mkIdent (labelTypeName ++ `casesOn)
  let forwardBranches := (← labelCasesForwardBranches h pure actions.toList).toArray
  let forwardProof ← `(term| fun hex => Exists.elim hex (fun l =>
    $casesOn (motive := fun l => $P l → $disjunction) l $forwardBranches*))
  -- Each disjunct supplies the witnesses for its constructor and a proof of P at that label.
  let reverseBranches ← actions.mapM fun act => do
    let body ← act.params.foldrM (init := ← `(term| ⟨_, $h⟩)) fun _ body =>
      `(term| Exists.elim $h (fun _ $h => $body))
    `(term| fun $h => $body)
  let reverseProof ← match reverseBranches.back? with
    | none => `(term| False.elim)
    | some last => reverseBranches.pop.foldrM (init := last) fun branch rest =>
      `(term| fun $h => Or.elim $h $branch $rest)
  let casesLemma ← `(command|set_option linter.unusedSectionVars false in
    theorem $labelCases ($P : $labelT -> Prop) :
      (∃ $label:ident : $labelT, $P $label) ↔
      $disjunction := ⟨$forwardProof, $reverseProof⟩)
  let derivedDef : DerivedDefinition := { name := labelCasesName, kind := .stateLike, params := #[], extraParams := #[], derivedFrom := {labelTypeName}, stx := casesLemma }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (casesLemma, mod)

def Module.mkInstantiationStructure [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    (mod : Module) : m (Array Command) := do
  let (fields, defaultFields) := Array.unzip <| ← mod.parameters.filterMapM fun p => do
    match p.kind with
    | .sort sortKind =>
      let sort ← p.ident
      match sortKind with
      | .enumSort =>
        -- Enum type: add default value of SortName_IndT
        let defaultType := Ident.toEnumConcreteType sort
        return some (← `(Command.structSimpleBinder| $sort:ident : Type := $defaultType),
                     ← `(Lean.Parser.Term.structInstField| $sort:ident := $defaultType))
      | .uninterpretedSort =>
        -- Regular sort: no default in the structure; defaults to PUnit in the Inhabited instance
        return some (← `(Command.structSimpleBinder| $sort:ident : Type),
                     ← `(Lean.Parser.Term.structInstField| $sort:ident := $(mkIdent ``PUnit)))
    | .userParameter =>
      let id ← p.ident
      return some (← `(Command.structSimpleBinder| $id:ident : $(p.type)),
                   ← `(Lean.Parser.Term.structInstField| $id:ident := $(mkIdent ``default)))
    | _ => return none
  let instances := #[``Repr].map Lean.mkIdent
  let structureCmd ← `(structure $instantiationType where $[$fields]* deriving $[$instances:ident],*)
  let inhabitedCmd ← `(command|
    instance : $(mkIdent ``Inhabited) $instantiationType where
      default := { $[$defaultFields]* })
  return #[structureCmd, inhabitedCmd]

/-! ## Public Label Assembly -/

def Module.assembleLabel [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Array Command × Module) := do
  let (labelDef, mod) ← mod.assembleLabelDef
  let (casesLemma, mod) ← mod.assembleLabelCasesLemma
  return (#[labelDef, casesLemma], mod)

/-! ## Next Action Assembly -/

def Module.assembleNext (mod : Module) : CommandElabM (Command × Module) := do
  mod.throwIfAlreadyDeclared assembledNextActName
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  -- The union binds each canonicalized instance once; per-action by-name references resolve against it.
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)
  let binders ← (baseParams ++ extraParams).mapM (·.binder)
  let acts ← mod.actions.mapM (fun s => do
    let name := Lean.mkIdent $ toExtName s.name
    let (params, _) ← mod.declarationAllParams s.name s.declarationKind
    let args ← params.mapM (·.arg)
    `(@$name $args*))
  let labelT ← mod.labelTypeStx
  let nextT ← `(term|$labelT → $(mkIdent ``VeilM) $(mkIdent ``Mode.external) $environmentTheory $environmentState $(mkIdent ``Unit))
  let label := mkIdent `label
  let casesOn := mkIdent $ Name.append label.getId `casesOn
  let attrs ← #[`nextSimp].mapM (fun attr => `(attrInstance| $(Lean.mkIdent attr):ident))
  let nextDef ← `(command|@[$attrs,*] def $assembledNextAct $[$(binders)]* : $nextT := fun ($label : $labelT) => $casesOn $acts*)
  let nextParam := { kind := .definitionParameter assembledNextActName .explicit, name := label.getId, «type» := labelT, userSyntax := .missing }
  let derivedDef : DerivedDefinition := { name := assembledNextActName, kind := .actionLike, params := #[nextParam], extraParams := extraParams, derivedFrom := actionNames, stx := nextDef }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (nextDef, mod)

/-! ## Next Transition Relation Assembly -/

/-- Assembles the `Next` transition relation from `NextAct`.
`Next rd st l st'` holds iff there exists an execution of `NextAct l`
from state `(rd, st)` to state `(rd, st')`. -/
def Module.assembleNextTransition (mod : Module) : CommandElabM (Command × Module) := do
  mod.throwIfAlreadyDeclared assembledNextName
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams, _) ←
    mod.declarationSplitParams assembledNextActName (.derivedDefinition .actionLike actionNames)
  let binders ← (baseParams ++ extraParams).mapM (·.binder)
  let labelT ← mod.labelTypeStx
  let nextTrT ← `(term| $environmentTheory → $environmentState → $labelT → $environmentState → Prop)
  let (rd, st, st', label) := (mkIdent `rd, mkIdent `st, mkIdent `st', mkIdent `label)
  let (nextActParams, _) ← mod.declarationAllParams assembledNextActName (.derivedDefinition .actionLike actionNames)
  let nextActArgs ← nextActParams.mapM (·.arg)
  let body ← `(term| (@$assembledNextAct $nextActArgs* $label).toTransitionDerived $rd $st $st')
  let attrs ← #[`actSimp, `nextSimp].mapM (fun attr => `(attrInstance| $(Lean.mkIdent attr):ident))
  let nextTrDef ← `(command|
    @[$attrs,*] def $assembledNext $[$(binders)]* : $nextTrT :=
      fun ($rd : $environmentTheory) ($st : $environmentState) ($label : $labelT) ($st' : $environmentState) => $body)
  let derivedDef : DerivedDefinition := { name := assembledNextName, kind := .actionLike, params := #[], extraParams := extraParams, derivedFrom := {assembledNextActName}, stx := nextTrDef }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (nextTrDef, mod)

-- FIXME: The following is just an expedient solution to the lack of soundness
-- of `Transition.toVeilM`. It is **NOT** meant to be maintained and should be
-- immediately removed once that issue is fixed.

def Module.assembleNextTrAndStep (mod : Module) : CommandElabM (Array Command × Module) := do
  mod.throwIfAlreadyDeclared assembledNextTrName
  mod.throwIfAlreadyDeclared assembledNextStepName
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)
  let binders ← (baseParams ++ extraParams).mapM (·.binder)
  let labelT ← mod.labelTypeStx
  let nextTrT ← `(term| $environmentTheory → $environmentState → $labelT → $environmentState → Prop)
  let (rd, st, st', label) := (mkIdent `rd, mkIdent `st, mkIdent `st', mkIdent `label)
  let branches ← mod.actions.mapM fun s => do
    let name := Lean.mkIdent <| toTransitionName <| toExtName s.name
    let (params, actualParams) ← mod.declarationAllParams s.name s.declarationKind
    let args ← (params ++ actualParams).mapM (·.arg)
    let actualBinders ← actualParams.mapM (·.binder)
    let actualBinders ← actualBinders.mapM bracketedBinderToFunBinder
    mkFunSyntax actualBinders <| ← `(@$name $args* $rd $st $st')
  let body ← `($label.$(mkIdent `casesOn) $branches*)
  let nextTrDef ← `(command|
    def $assembledNextTr $[$(binders)]* : $nextTrT :=
      fun ($rd : $environmentTheory) ($st : $environmentState) ($label : $labelT) ($st' : $environmentState) => $body)
  let nextTrDerivedDef : DerivedDefinition := { name := assembledNextTrName, kind := .actionLike, params := #[], extraParams := extraParams, derivedFrom := actionNames, stx := nextTrDef }
  let mod ← mod.registerDerivedDefinition nextTrDerivedDef
  let nextStepT ← `(term| $environmentTheory → $environmentState → $environmentState → Prop)
  let nextTrArgs ← (baseParams ++ extraParams).mapM (·.arg)
  let nextStepDef ← `(command|
    def $assembledNextStep $[$(binders)]* : $nextStepT :=
      fun ($rd : $environmentTheory) ($st : $environmentState) ($st' : $environmentState) =>
        ∃ $label:ident : $labelT, @$assembledNextTr $nextTrArgs* $rd $st $label:ident $st')
  let nextStepDerivedDef : DerivedDefinition := { name := assembledNextStepName, kind := .actionLike, params := #[], extraParams := extraParams, derivedFrom := {assembledNextTrName}, stx := nextStepDef }
  let mod ← mod.registerDerivedDefinition nextStepDerivedDef
  return (#[nextTrDef, nextStepDef], mod)

/-! ## Init Predicate Assembly -/

/-- Assembles the `Init` predicate from the initializer.
`Init rd st` holds iff `st` is a valid initial state under theory `rd`. -/
def Module.assembleInit (mod : Module) : CommandElabM (Command × Module) := do
  mod.throwIfAlreadyDeclared assembledInitName
  -- Get the initializer transition name
  let initTrName := Lean.mkIdent $ toTransitionName (toExtName initializerName)
  -- Get parameters for the initializer
  let (initParams, _) ← mod.declarationAllParams initializerName (.procedure .initializer)
  let initArgs ← initParams.mapM (·.arg)
  -- Get base parameters
  let initExtraParams := Array.flatten <|
    mod.procedures.filterMap (fun a => if initializerName == a.name then .some a.extraParams else .none)
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let baseParams ← mod.declarationBaseParams (.derivedDefinition .actionLike actionNames)
  -- We need `Inhabited σ` since we use `default` as the pre-state
  let inhType ← `(term| $(mkIdent ``Inhabited).{1} $environmentState)
  let inhParam : Parameter := { kind := .definitionParameter assembledInitName .typeclass, name := `σ_inhabited, «type» := inhType, userSyntax := .missing }
  let initExtraParams := initExtraParams.push inhParam
  let binders ← (baseParams ++ initExtraParams).mapM (·.binder)
  let initT ← `(term| $environmentTheory → $environmentState → Prop)
  let (rd, st) := (mkIdent `rd, mkIdent `st)
  -- We use `default` as the pre-state; this matches the behaviour in the explicit model checker
  let body ← `(term| @$initTrName $initArgs* $rd $(mkIdent ``default) $st)
  let attrs ← #[`actSimp, `nextSimp].mapM (fun attr => `(attrInstance| $(Lean.mkIdent attr):ident))
  let initDef ← `(command|
    @[$attrs,*] def $assembledInit $[$(binders)]* : $initT :=
      fun ($rd : $environmentTheory) ($st : $environmentState) => $body)
  let derivedDef : DerivedDefinition := { name := assembledInitName, kind := .actionLike, params := #[], extraParams := initExtraParams, derivedFrom := {initializerName}, stx := initDef }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (initDef, mod)

/-! ## Relational Transition System Assembly -/

/-- Assembles a `RelationalTransitionSystem` instance combining `Assumptions`, `Init`, and `Next`.
    This is a noncomputable definition that uses Classical logic. -/
def Module.assembleRelationalTransitionSystem [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) : m (Command × Module) := do
  mod.throwIfAlreadyDeclared assembledRTSName
  let sorts ← mod.uninterpretedParamIdents
  -- Module parameter binders: (node : Type) (n : Nat) etc.
  let sortBinders ← mod.uninterpretedParamBinders
  -- Inhabited instances for every sort: [Inhabited node]
  let inhabitedBinders ← mod.assumeForEverySort ``Inhabited
  -- User-defined typeclass parameters
  let userDefinedParams : Array Parameter := mod.parameters.filter fun p =>
    match p.kind with
    | .moduleTypeclass .userDefined => true
    | _ => false
  let userDefinedBinders ← userDefinedParams.mapM (·.binder)
  let allBinders := sortBinders ++ inhabitedBinders ++ userDefinedBinders
  -- Construct type arguments
  let theoryT ← mod.theoryStx
  let stateT ← `(term| $(mkIdent stateName) ($fieldAbstractDispatcher $sorts*))
  let labelT ← `(term| $labelType $sorts*)
  -- Construct the RTS type
  let rtsType ← `(term| $(mkIdent ``RelationalTransitionSystem) $theoryT $stateT $labelT)
  -- Construct field values with explicit type annotations
  let (ρArg, σArg, χArg) := (mkIdent `ρ, mkIdent `σ, mkIdent `χ)
  let assumptionsVal ← `(term| $assembledAssumptions ($ρArg := $theoryT) $sorts*)
  let initVal ← `(term| $assembledInit ($ρArg := $theoryT) ($σArg := $stateT) ($χArg := $fieldAbstractDispatcher $sorts*) $sorts*)
  let nextVal ← `(term| $assembledNext ($ρArg := $theoryT) ($σArg := $stateT) ($χArg := $fieldAbstractDispatcher $sorts*) $sorts*)
  -- Generate the definition
  let attrs ← #[`actSimp, `nextSimp].mapM (fun attr => `(attrInstance| $(Lean.mkIdent attr):ident))
  let rtsDef ← `(command|
    open Classical in
    @[$attrs,*] noncomputable def $assembledRTS $[$allBinders]* : $rtsType where
      assumptions := $assumptionsVal
      init := $initVal
      tr := $nextVal)
  -- Register as derived definition
  let derivedFrom := Std.HashSet.ofArray #[assembledAssumptionsName, assembledInitName, assembledNextName]
  let derivedDef : DerivedDefinition := { name := assembledRTSName, kind := .actionLike, params := #[], extraParams := userDefinedParams, derivedFrom := derivedFrom, stx := rtsDef }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (rtsDef, mod)

end Veil
