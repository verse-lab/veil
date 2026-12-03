module

public meta import Veil.Frontend.DSL.Module.Util.StateTheory

public meta section

open Lean Parser Elab Command Term Meta Tactic

namespace Veil

/-! ## Data Types -/

inductive TheoryAndStateTermTemplateArgKind where
  | theory
  /-- When destructing an abstract state, `suffix` is appended to each field.

  When destructing a concrete state, `suffixConc` is appended to each concrete
  field and `suffix` is appended to its abstract view after applying
  `FieldRepresentation.get`.

  When either is `none`, no suffix is appended in the corresponding case. -/
  | state (suffix suffixConc : Option String)

/-- How state fields exposed by `withTheoryAndStateTermTemplate` are represented. -/
inductive StateFieldView where
  /-- The state contains concrete representation fields, which must be converted
  with `FieldRepresentation.get`. -/
  | concrete
  /-- The state fields are already abstract and can be exposed directly. -/
  | abstract

/-! ## Assertion Creation & Registration -/

def _root_.Lean.TSyntax.getPropertyName (stx : TSyntax `propertyName) : Name :=
  match stx with
  | `(propertyName| [$id]) => id.getId.eraseMacroScopes
  | _ => unreachable!

def Module.mkAssertion [Monad m] (mod : Module) (kind : StateAssertionKind) (name : Option (TSyntax `propertyName)) (prop : Term) (stx : Syntax) : m StateAssertion := do
  let name := nameForAssertion mod kind name
  let defaultSets := Std.HashSet.emptyWithCapacity.insert mod.defaultAssertionSet
  return { kind := kind, name := name, extraParams := #[], term := prop, userSyntax := stx, inSets := defaultSets }
where
  nameForAssertion (mod : Module) (kind : StateAssertionKind) (name : Option (TSyntax `propertyName)) : Name :=
    match name with
    | some name => name.getPropertyName
    | none =>
      let sz := (mod.assertions.filter (·.kind == kind)).size
      Name.mkSimple $ match kind with
      | .safety => s!"safety_{sz}"
      | .invariant => s!"inv_{sz}"
      | .assumption => s!"assumption_{sz}"
      | .trustedInvariant => s!"trusted_inv_{sz}"
      | .termination => s!"termination_{sz}"
      | .stateConstraint => s!"state_constraint_{sz}"

def Module.registerAssertion [Monad m] [MonadError m] (mod : Module) (sc : StateAssertion) : m Module := do
  mod.throwIfAlreadyDeclared sc.name
  let mut mod := { mod with assertions := mod.assertions.push sc, _declarations := mod._declarations.insert sc.name sc.declarationKind }
  for set in sc.inSets do
    let currentAssertions := mod._assertionSets.getD set Std.HashSet.emptyWithCapacity
    mod := { mod with _assertionSets := mod._assertionSets.insert set (currentAssertions.insert sc.name) }
  return mod

/-! ## Tactic Infrastructure -/

section AssertionElab

syntax (name := veil_exact_theory) "veil_exact_theory" : tactic
syntax (name := veil_exact_state) "veil_exact_state" : tactic

/-- Keep the default tactic syntax in Veil's imported IR. A tactic default
compiled in the model's file would wait for the checked environment when Lean
evaluates it, including earlier action workers in a parallel block. -/
def exactTheoryAutoTactic : Syntax := (Unhygienic.run `(tacticSeq| veil_exact_theory)).raw

/-- State counterpart to `exactTheoryAutoTactic`. -/
def exactStateAutoTactic : Syntax := (Unhygienic.run `(tacticSeq| veil_exact_state)).raw

/-- Find the newest implementation-detail binding with `userName`. Generated
bindings, such as theory field views and the state binding of each action
statement, reuse their names at successive openings, so reverse lookup selects
the one from the most recent opening. -/
private def findImplementationDetail? (lctx : LocalContext)
    (userName : Name) : Option LocalDecl :=
  lctx.findDeclRev? fun decl =>
    if decl.kind == .implDetail && decl.userName == userName then
      some decl
    else
      none

/-- Reconstruct a `Theory` term from the hypotheses in the context. -/
def elabExactTheory : TacticM Unit := do
  let mod ← getCurrentModule
  let lctx ← getLCtx
  let comp := mod.immutableComponents.map fun field =>
    let implementationDetailName := mkVeilImplementationDetailName field.name
    match findImplementationDetail? lctx implementationDetailName with
    | some decl => Lean.mkIdent decl.userName
    | none => Lean.mkIdent field.name
  let constr <- `(term| (⟨$[$comp],*⟩ : $(← mod.theoryStx)))
  trace[veil.debug] "theory constr: {constr}"
  Tactic.evalTactic $ ← `(tactic| exact $constr)

def elabExactState : TacticM Unit := withMainContext do
  let mod ← getCurrentModule
  let comp := mod.mutableComponents.map (·.name)
  -- find all available state components in the local context
  let lctx ← getLCtx
  -- Inside an action, every statement binds the state it executes in (see
  -- `openStateAround`); read each field from it.
  let currentState? := findImplementationDetail? lctx currentStateBindingName
  -- Elsewhere, find the concrete field from the value of the `fieldname` local
  -- declaration, or else from the `fieldname_conc` local declaration.
  -- NOTE: Keep the
  -- `fieldname_conc` fallback: terms built with `withTheoryAndState` or
  -- `withTheoryAndStateFn` (invariants, ghost definitions, ...) still need it.
  -- There `fieldname` is an ordinary `let` of `get fieldname_conc`, and a user
  -- binder of the same name (e.g. `∀ fieldname, ...`) shadows it, leaving the
  -- `casesOn` binder `fieldname_conc` as the only way to the field. See the
  -- `ghost_under_shadowing_binder` invariant in
  -- `VeilTest/Tactics/VeilExactState.lean`.
  let actualFields : Array Term ← comp.mapM fun nm => do
    if let some st := currentState? then
      `(term| $(mkIdent st.userName).$(mkIdent nm))
    else try
      let some ldecl := lctx.findFromUserName? nm
        | throwError "state component {nm} is not available in the local context"
      let some v := ldecl.value? true
        | throwError "state component {nm} has no value in the local context"
      let v := match_expr v with
        | id _ vv => vv | _ => v
      match_expr v with
      | Veil.FieldRepresentation.get _ _ _ _ cf =>
        if let .fvar fv := cf
        then let nm ← fv.getUserName ; `(term| $(mkIdent nm) )
        else delabVeilExpr cf
      | _ => throwError "unable to extract concrete field from state component {ldecl.userName}"
    catch _ =>
      let conc := nm.appendAfter "_conc"
      let some ldecl := lctx.findFromUserName? conc
        | throwError "state component {nm} is not available in the local context (neither {nm} nor {conc})"
      `(term| $(mkIdent ldecl.userName) )
  -- NOTE: It is very weird that if not doing it using `exact`
  -- (e.g., instead constructing the state `Expr` and using
  -- `closeMainGoalUsing`), then some meta-variable (e.g.,
  -- `IsSubStateOf` arguments) synthesis will fail.
  let constr ← `(term| (⟨$[$actualFields],*⟩ : $(← mod.stateStx)))
  trace[veil.debug] "state constr: {constr}"
  Tactic.evalTactic $ ← `(tactic| exact $constr)

elab_rules : tactic
  | `(tactic| veil_exact_theory) => elabExactTheory
  | `(tactic| veil_exact_state) => elabExactState

/-! ## Theory/State Template Infrastructure -/

/-- Given `t : Prop` which accesses fields of theory and/or state,
returns the proper "wrapper" term which pattern-matches over theory
and/or and state, thus making all their fields accessible in `t`.
`t` can depend on the field names of theory and state. The pattern-matches
are generated according to `targets`.
- `motiveType`: Optional type to use for the motive in the `casesOn` eliminators;
  if `none`, the motive type will be `_` (to be inferred).
- `stateSortTerm`: Optional term to use as the sort argument for state casesOn.
- `freshFieldNames`: bind the fields under fresh names instead of their own, for a `t`
  that refers to them only through the identifiers it is given. No field can then
  capture an identifier of `t`, as a field named `core` would capture the `core` of
  `LocalRProp` in its `core_eq`. -/
def Module.withTheoryAndStateTermTemplate (mod : Module)
  -- The `Bool` below indicates whether to wrap the `Term` with `readFrom`/`getFrom`
  (targets : List (TheoryAndStateTermTemplateArgKind × Term × Bool))
  (motiveType : Option Term)
  (t : Array Ident /- field names of theory -/ →
       Array Ident /- field names of state -/ →
       MetaM (TSyntax `term))
  (fieldRepInstance : Term := fieldRepresentation)
  (stateSortTerm : Option Term := none)
  (stateView : StateFieldView := .concrete)
  (freshFieldNames : Bool := false)
  : MetaM (TSyntax `term) := do
  let motive := mkIdent `motive
  let motiveBody ← match motiveType with
    | some ty => `(fun _ => $ty)
    | none => `(fun _ => _)
  let (theoryName, stateName) := (mod.name ++ theoryName, mod.name ++ stateName)
  let casesOnTheory := theoryName ++ `casesOn
  let casesOnState := stateName ++ `casesOn
  let binderNames (fields : Array Ident) : MetaM (Array Ident) :=
    if freshFieldNames then fields.mapM fun f => Lean.mkIdent <$> mkFreshUserName f.getId
    else pure fields
  let theoryFields ← binderNames (← getFieldIdentsForStruct theoryName)
  let stateFields ← binderNames (← getFieldIdentsForStruct stateName)
  let stateFieldsWithSuffix suf : Array Ident :=
    stateFields.map fun (f : Ident) => f.getId.appendAfter suf |> Lean.mkIdent
  let t ← t theoryFields stateFields
  targets.foldrM (init := t) fun (kind, i, wrap?) body => do
    match kind with
    | .theory =>
      let tmp ← mkFunSyntax theoryFields body
      let i ← if wrap? then `(term| $(mkIdent ``readFrom) $i) else pure i
      `(term|
        @$(mkIdent casesOnTheory) $(← mod.uninterpretedParamIdents)*
        ($motive := $motiveBody) ($i) ($tmp))
    | .state suffix suffixConc =>
      let sfs := suffix.elim stateFields stateFieldsWithSuffix
      let sfsConc := suffixConc.elim stateFields stateFieldsWithSuffix
      let (binders, body') ← match stateView with
        | .abstract => pure (sfs, body)
        | .concrete => do
          -- Annotate types here, otherwise there can be issues like `f a`,
          -- where `f` has a complicated type definitionally equal to
          -- `node → Bool`: coercions will not be inserted to make `f a` a Prop.
          let fieldTypes ← mod.mutableComponents.mapM (·.typeStx)
          let bundled := sfs.zip fieldTypes |>.zip sfsConc
          let body' ← bundled.foldrM (init := body) fun ((f, ty), fConc) b => do
            `(let $f:ident : $ty := ($fieldRepInstance _).$(mkIdent `get) $fConc:ident ; $b)
          pure (sfsConc, body')
      let tmp ← mkFunSyntax binders body'
      let sortTerms : Array Term ← match stateSortTerm with
        | some sortTerm => pure #[sortTerm]
        | none => match stateView with
          | .concrete =>
            pure ((← mod.uninterpretedParamIdentsForTheoryOrState true).map (fun i => (i : Term)))
          | .abstract =>
            -- `State` takes only the dispatcher; the abstract instantiation
            -- is `FieldAbstractType` at the module's sorts.
            pure #[← `($fieldAbstractDispatcher $(← mod.uninterpretedParamIdents)*)]
      let i ← if wrap? then `(term| $(mkIdent ``getFrom) $i) else pure i
      `(term|
        @$(mkIdent casesOnState) $sortTerms*
        ($motive := $motiveBody) ($i) ($tmp))

/-! ## Convenience Wrappers -/

/-- This is used wherever we want to define a predicate over the
background theory (e.g. in `assumption` definitions). Instead of
writing `fun th => Pred`, this will pattern-match over the theory and
make all its fields accessible for `Pred`. -/
def withTheory (t : Term) (motiveType : Option Term) : MetaM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Term) := do
  let mut mod ← getCurrentModule
  let th := mkIdent `th
  let fn ← do
    let tmp ← mod.withTheoryAndStateTermTemplate [(.theory, th, true)] motiveType (fun _ _ => pure t)
    `(term| (fun ($th : $environmentTheory) => $tmp))
  -- See NOTE(SUBTLE) to see why this is not actually ill-typed.
  let binders := #[← `(bracketedBinder| ($th : autoParam $environmentTheory $(mkIdent ``exactTheoryAutoTactic)))]
  return (binders, ← `(term|$fn $th))

/-- This is used wherever we want to define a predicate over the
background theory and the mutable state (e.g. in `invariant`
definitions). Instead of writing `fun th st => Pred`, this will
pattern-match over the theory and state and make all their fields
accessible for `Pred`. This was previously called `funcasesM`. -/
def withTheoryAndState (t : Term) (motiveType : Option Term) (fieldRepInstance : Term := fieldRepresentation) : MetaM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Term) := do
  let mut mod ← getCurrentModule
  let (th, st) := (mkIdent `th, mkIdent `st)
  let fn ← do
    let tmp ← mod.withTheoryAndStateTermTemplate [(.theory, th, true), (.state .none "_conc", st, true)] motiveType (fun _ _ => pure t) (fieldRepInstance := fieldRepInstance)
    `(term| (fun ($th : $environmentTheory) ($st : $environmentState) => $tmp))
  -- NOTE(SUBTLE): `by veil_exact_theory` and `by veil_exact_state` work in a
  -- counter-intuitive way when applied to assertions. Concretely, these tactics
  -- always construct a term of type `Theory` and `State` respectively (rather
  -- than `ρ` or `σ` — the generic types). In other words, `$th :
  -- $environmentTheory := by veil_exact_theory` is ILL TYPED. However, since in
  -- `defineAssertion` we make the `ρ` and `σ` arguments _implicit_, and these
  -- binders are _explicit_ (and thus evaluated first), `by veil_exact_theory`
  -- effectively "forces" the `ρ` and `σ` arguments to be instantiated with the
  -- _concrete_ `Theory` and `State`. Basically, whenever these default arguments
  -- are evaluated (i.e. not provided explicitly), the assertion is forced to be
  -- evaluated with `ρ := Theory` and `σ := State`.
  let binders := #[
    ← `(bracketedBinder| ($th : autoParam $environmentTheory $(mkIdent ``exactTheoryAutoTactic))),
    ← `(bracketedBinder| ($st : autoParam $environmentState $(mkIdent ``exactStateAutoTactic)))]
  return (binders, ← `(term|$fn $th $st))

/-- Variant of `withTheoryAndState` that uses specific types for theory and
state rather than the environment theory `ρ` and environment state `σ`. We use
this to elaborate assertions in `sat trace` commands. -/
def withTheoryAndStateFn (mod : Module) (t : Term) (motiveType : Option Term) (theoryT stateT : Term)
    (fieldRepInstance : Term) (stateSortTerm : Term) : MetaM Term := do
  let (th, st) := (mkIdent `th, mkIdent `st)
  -- Ghost relations' default `st` parameter uses `by veil_exact_state`, which
  -- constructs `@State χ`.
  -- We need `χ` in scope so the tactic can resolve it.
  let t' ← `(let $(mkIdent fieldConcreteTypeName) := $stateSortTerm; $t)
  let tmp ← mod.withTheoryAndStateTermTemplate
    [(.theory, th, true), (.state .none "_conc", st, true)]
    motiveType
    (fun _ _ => pure t')
    fieldRepInstance
    (stateSortTerm := some stateSortTerm)
  `(term| (fun ($th : $theoryT) ($st : $stateT) => $tmp))

/-! ## Term Creation -/

/-- The result of elaborating a Veil term together with its generated syntax
fragments and definition body. -/
structure ElaboratedVeilTerm where
  -- TODO: The Parameter metadata needs a systematic way to describe the exact
  -- binder order of generated Lean declarations. Assertion/ghost/assembled
  -- definitions currently store user params, generated theory/state binders,
  -- and extracted Decidable params in different places, so later code has to
  -- reconstruct the binder order in fragile declaration-kind-specific ways.
  /-- Extracted `Decidable` instance parameters; pass through
  `Module.canonicalizeExtraParams` before storing in the `Module`. -/
  extraParams : Array Parameter
  thstBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  term : Term
  expr : Expr

/-- Elaborates the term with all state and theory variables bound (or just
theory if `justTheory` is true). When `quantifyCapitals` is true,
capitalized variables are universally quantified via `uqc%` (only valid for
`Prop`-returning terms). The `motiveType` parameter controls the motive used
in the `casesOn` eliminators. -/
def Module.mkVeilTerm (mod : Module) (name : Name) (dk : DeclarationKind) (params : Option (TSyntax `Lean.explicitBinders)) (term : Term)
  (motiveType : Option Term) (justTheory : Bool := false) (quantifyCapitals : Bool := false) : TermElabM ElaboratedVeilTerm := withExporting (isExporting := true) do
  -- Default theory/state arguments store tactic syntax in auxiliary declarations.
  -- These are part of the public signature of an assertion or ghost definition.
  withDeclName ((← getCurrNamespace) ++ name) do
  let baseParams ← mod.declarationBaseParams dk
  let binders ← baseParams.mapM (·.binder)
  let paramBinders ← Option.stxArrMapM params toBracketedBinderArray
  -- We don't `universallyQuantifyCapitals` after `withTheory` /
  -- `withTheoryAndState` because we want to have the universal
  -- quantification as deeply inside the term as possible, rather than above
  -- the binders for `rd` and `st` introduced below.
  let body ← if quantifyCapitals then `(uqc% ($term:term)) else pure term
  let (thstBinders, term') ← if justTheory then withTheory body motiveType else withTheoryAndState body motiveType
  let term' := Syntax.inheritSourceSpanFrom term' term
  -- Record the `Decidable` instances that are needed for the assertion.
  let allBinders := binders ++ paramBinders ++ thstBinders
  let (insts, expr) ← elabBinders allBinders $ fun vs => do
    let (insts, expr) ← getRequiredDecidableInstances name term' (dsimpSubReaderSubStateRefl >=> foldFieldRepresentationGet)
    let expr ← instantiateMVars expr
    -- Segment `vs`
    let baseFVars := vs.extract 0 binders.size
    let paramFVars := vs.extract binders.size (binders.size + paramBinders.size)
    let thstFVars := vs.extract (binders.size + paramBinders.size) vs.size
    let decMVars := insts.map (·.2)
    -- Binder infos are intentionally mixed here:
    -- * module-level base parameters should be implicit,
    -- * user parameters and the theory/state arguments keep their binder info,
    -- * extracted `Decidable` metavariables become typeclass arguments.
    let expr ← Meta.mkLambdaFVars (paramFVars ++ decMVars ++ thstFVars) expr
      (binderInfoForMVars := BinderInfo.instImplicit)
    let expr ← Meta.mkLambdaFVarsImplicit baseFVars expr
    let expr ← instantiateMVars expr
    if expr.hasMVar then
      throwError "mvar(s) exist in the elaborated assertion expression. Consider adding more type annotations."
    pure (insts, expr)
  trace[veil.debug] "insts: {insts.map (·.1)}"
  let extraParams : Array Parameter := insts.mapIdx (fun i (decT, _) => { kind := .definitionParameter name .typeclass, name := Name.mkSimple s!"{name}_dec_{i}", «type» := decT, userSyntax := .missing })
  return {
    extraParams := extraParams
    thstBinders := thstBinders
    term := term'
    expr := expr
  }

end AssertionElab

end Veil
