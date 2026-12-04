module

public meta import Veil.Frontend.DSL.Module.Util.LocalTheoryProp

public meta section

open Lean Parser Elab Command Term Meta Tactic

namespace Veil

/-- Mark instances whose core is supplied by Veil's locality generator. -/
private initialize generatedLocalRProp : TagAttribute ←
  registerTagAttribute `veil_generated_local_rprop "A Veil-generated LocalRProp instance"

/-- Identify the default conjunction instance so removing it also disables the fast path. -/
private initialize conjunctionLocalRProp : TagAttribute ←
  registerTagAttribute `veil_conjunction_local_rprop "Veil's default LocalRProp conjunction instance"

initialize registerTraceClass `veil.localRProp.assembly

/-! ## LocalRProp Typeclass Declaration -/

-- The return type may be `Prop` or the value type of a ghost function. The
-- environment and representation remain class parameters: cross-representation
-- equality is proved separately by `defineLocalAbstractEqForStatePredicate`.

/-- Declare the `LocalRProp` typeclass for the module.
Its general form is:
```lean
class LocalRPropTC /- module parameters -/ {α : Sort u} (post : ρ → σ → α)
where
  core :
    /- types of fields of `Theory`, connected with `→` -/ →
    /- types of _canonical_ fields of `State`, connected with `→` -/ → α
  core_eq : ∀ (th : ρ) (st : σ),
    post th st = core /- fields of `Theory` -/ /- _canonical_ fields of `State` -/
```
-/
def Module.declareLocalRPropTC (mod : Module) : MetaM (List Command) := do
  -- this can be given fewer parameters, but for simplicity we give it all of them
  let params := mod.parameters
  let paramBinders ← params.mapM (·.binder)
  -- build binders
  let post ← Lean.mkIdent <$> mkFreshUserName `post
  let codomain ← Lean.mkIdent <$> mkFreshUserName `α
  let core := mkIdent `core ; let core_eq := mkIdent `core_eq
  -- build the type of `core`
  let coreType ← do
    let theoryFields ← mod.immutableComponents.mapM (·.getSimpleBinder >>= getSimpleBinderType)
    let stateFields ← mod.mutableComponents.mapM (·.getSimpleBinder >>= getSimpleBinderType)
    mkArrowStx ((theoryFields ++ stateFields).toList) codomain
  -- build the type of `core_eq`
  let th ← Lean.mkIdent <$> mkFreshUserName `th
  let st ← Lean.mkIdent <$> mkFreshUserName `st
  let coreEqType ← do
    -- Fresh field names: a field named `core` would capture `core` here.
    let body ← mod.withTheoryAndStateTermTemplate [(.theory, th, true), (.state .none "_conc", st, true)] (some codomain) (freshFieldNames := true) fun theoryFieldNames stateFieldNames =>
      pure <| Syntax.mkApp core (theoryFieldNames ++ stateFieldNames)
    `(term| ∀ ($th : $environmentTheory) ($st : $environmentState),
    $post $th $st = $body)
  let cmd1 ← do
    let binders := paramBinders
      |>.push (← `(bracketedBinder| {$codomain : Sort _}))
      |>.push (← `(bracketedBinder| ($post : $environmentTheory → $environmentState → $codomain)))
    `(command| class $localRPropTC $[$binders]* where
      $core:ident : $coreType
      $core_eq:ident : $coreEqType)
  let cmd2 ← `(command| attribute [$(mkIdent `nextSimp):ident] $(mkIdent <| localRPropTCName ++ `core):ident)
  -- Instance for composing `LocalRProp` over `∧`:
  -- Given `[LocalRProp p]` and `[LocalRProp q]`, derive `LocalRProp (fun th st => p th st ∧ q th st)`.
  -- This allows `Invariants` (a conjunction) to automatically get a `LocalRProp` instance.
  let cmd3 ← do
    let implBinders ← paramBinders.mapM mkImplicitBinder
    let p ← Lean.mkIdent <$> mkFreshUserName `p ; let q ← Lean.mkIdent <$> mkFreshUserName `q
    let inst1 ← Lean.mkIdent <$> mkFreshUserName `inst1 ; let inst2 ← Lean.mkIdent <$> mkFreshUserName `inst2
    let args ← params.mapM (·.arg)
    let fieldNames : Array Ident := (mod.immutableComponents ++ mod.mutableComponents).map fun sc => mkIdent sc.name
    let fieldBinders : Array (TSyntax ``Lean.Parser.Term.funBinder) ← fieldNames.mapM fun f => `(Lean.Parser.Term.funBinder| $f)
    let fieldArgs : Array Term ← fieldNames.mapM fun f => `(term| $f)
    let coreFn ← mkFunSyntax fieldBinders (← `(term| $inst1.$(mkIdent `core) $fieldArgs* ∧ $inst2.$(mkIdent `core) $fieldArgs*))
    `(command| @[veil_generated_local_rprop, veil_conjunction_local_rprop]
        scoped instance $[$implBinders]* ($p $q : $(mkIdent ``SProp) $environmentTheory $environmentState)
        [$inst1 : @$localRPropTC $args* Prop $p] [$inst2 : @$localRPropTC $args* Prop $q] :
        @$localRPropTC $args* Prop (fun $th $st => $p $th $st ∧ $q $th $st) where
      $core:ident := $coreFn
      $core_eq:ident := fun $th $st => $(mkIdent ``congrArg₂) $(mkIdent ``And) ($inst1.$(mkIdent `core_eq) $th $st) ($inst2.$(mkIdent `core_eq) $th $st))
  -- Trivial instance for `⊤` and `⊥`
  let cmds ← ([mkIdent ``True, mkIdent ``False] : List Term).mapM (defineTrivialInstances params paramBinders)
  return [cmd1, cmd2, cmd3] ++ cmds
where
  defineTrivialInstances (params : Array Parameter) (paramBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (body : Term) : MetaM Command := do
    -- CHECK Some things here should not require recomputation, like `params.mapM (·.arg)`?
    let args ← params.mapM (·.arg)
    let args := args ++ #[← `(Prop), ← `(fun _ _ => $body)]
    let binders ← paramBinders.mapM mkImplicitBinder
    let wildcards : Array (TSyntax ``Lean.Parser.Term.funBinder) ← do
      let wc ← `(Lean.Parser.Term.funBinder| _ )
      pure <| Array.replicate (mod.immutableComponents.size + mod.mutableComponents.size) wc
    let coreStx ← mkFunSyntax wildcards (← `(term| $body))
    `(command| @[veil_generated_local_rprop]
        scoped instance $[$binders]* : @$localRPropTC $args* where
      core := $coreStx
      core_eq := fun _ _ => rfl)

/-! ## Simplification Infrastructure -/

private structure StatePredicateLayout where
  params : Array Parameter
  thPos : Nat
  stPos : Nat

private def Module.localDeclarationName? (mod : Module) (fullName : Name) : Option Name :=
  if mod._declarations.contains fullName then
    some fullName
  else
    -- `_declarations` stores the names as module-local DSL names, while the
    -- simplifier sees the fully qualified Lean constants added under the
    -- current namespace. Keep only the declaration suffix before consulting
    -- the metadata table.
    let localName := fullName.updatePrefix Name.anonymous
    if mod._declarations.contains localName then some localName else none

private def Module.statePredicateExprParams [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    (mod : Module) (nm : Name) (dk : DeclarationKind) : m (Array Parameter) := do
  -- TODO Replace this reconstruction with a systematic Parameter-layout API.
  -- Locality needs the exact binder order of generated Lean declarations, but
  -- assertion, ghost, and assembled-definition metadata currently split user
  -- params, extracted Decidable params, and generated theory/state binders
  -- differently.
  let (baseParams, extraParams, actualParams) ← mod.declarationSplitParams nm dk
  -- TODO State assertions and assembled invariant-like definitions do have
  -- theory/state binders in their generated Lean declarations. Assertions get
  -- defaults from `withTheoryAndState` (`:= by veil_exact_theory/state`), while
  -- `Invariants`/`Safeties` get explicit `rd`/`st` binders from assembly.
  -- Their metadata does not record those binders as `Parameter`s, unlike ghost
  -- definitions where `defineGhostDefinition` tags `thstBinders` as
  -- `.theoryArg`/`.stateArg`. The synthetic params below paper over that gap.
  let thParam := { kind := .theoryArg, name := `th, «type» := ← `(term| $environmentTheory), userSyntax := .missing }
  let stParam := { kind := .stateArg, name := `st, «type» := ← `(term| $environmentState), userSyntax := .missing }
  match dk with
  | .stateAssertion k =>
    unless isStateAssertionWithState k do
      throwError "{nm} is not a state assertion with a state argument"
    pure <| baseParams ++ extraParams ++ #[thParam, stParam]
  | .derivedDefinition (.ghost _) _ =>
    let (userParams, thstParams) := actualParams.partition fun p => p.kind != .theoryArg && p.kind != .stateArg
    unless (thstParams.any (·.kind == .theoryArg) && thstParams.any (·.kind == .stateArg)) do
      throwError "state ghost definition {nm} does not carry theory/state argument metadata"
    -- `mkVeilTerm` elaborates ghost definitions as
    --   module params, user params, extracted Decidable params, th, st.
    -- `declarationSplitParams` intentionally separates extra params from
    -- actual params, so reassemble the order used by the Lean declaration.
    pure <| baseParams ++ userParams ++ extraParams ++ thstParams
  | .derivedDefinition .invariantLike _ =>
    pure <| baseParams ++ extraParams ++ #[thParam, stParam]
  | _ =>
    throwError "{nm} is not a recognized LocalRProp state predicate"
where
  isStateAssertionWithState : StateAssertionKind → Bool
  | .assumption => false
  | .invariant | .safety | .trustedInvariant | .termination | .stateConstraint => true

private def Module.statePredicateLayout [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    (mod : Module) (nm : Name) : m StatePredicateLayout := do
  let some dk := mod._declarations[nm]?
    | throwError "statePredicateLayout: {nm} not found in module declarations"
  let params ← mod.statePredicateExprParams nm dk
  let some thPos := params.findIdx? (·.kind == .theoryArg)
    | throwError "statePredicateLayout: missing theory argument for {nm}"
  let some stPos := params.findIdx? (·.kind == .stateArg)
    | throwError "statePredicateLayout: missing state argument for {nm}"
  pure { params, thPos, stPos }

private def Module.statePredicateLayout? [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    (mod : Module) (nm : Name) : m (Option StatePredicateLayout) := do
  try
    pure (some (← mod.statePredicateLayout nm))
  catch _ =>
    pure none

private def mkStatePredicateSelf (f : Sum Name Expr) (args : Array Expr) (layout : StatePredicateLayout) : MetaM Expr := do
  let th := args[layout.thPos]!
  let st := args[layout.stPos]!
  let thName ← mkFreshUserName `th
  let stName ← mkFreshUserName `st
  -- Well, is there any better way to write this?
  withLocalDeclsDND #[(thName, (← inferType th).consumeMData), (stName, (← inferType st).consumeMData)] fun ldecls => do
    let argsAbstracted := args.set! layout.thPos ldecls[0]! |>.set! layout.stPos ldecls[1]!
    let t ← match f with
      | Sum.inl fName => mkAppOptM fName <| argsAbstracted.map some
      | Sum.inr fExpr => pure <| mkAppN fExpr argsAbstracted
    mkLambdaFVarsWithAppSuffixEta ldecls t

private def getLocalRPropInst (f : Expr) (args : Array Expr) : SimpM (Option (Expr × Expr × Expr)) := do
  let some fName := f.constName? | return none
  let mod ← getCurrentModule
  let some nm := mod.localDeclarationName? fName | return none
  let some layout ← mod.statePredicateLayout? nm | return none
  unless args.size == layout.params.size do return none
  unless mod.parameters.size ≤ layout.params.size do return none
  let self ← mkStatePredicateSelf (.inr f) args layout
  let targetInstName ← resolveGlobalConstNoOverloadCore localRPropTCName
  -- TODO: this relies on the invariant that generated state-predicate
  -- declarations take `mod.parameters` as their exact binder prefix, and that
  -- `LocalRProp` is parameterized by precisely those module parameters. This
  -- should eventually come from a systematic Parameter-layout API instead of
  -- slicing raw application arguments by prefix length.
  let localRPropArgs := args.take mod.parameters.size
  let targetInstType ← mkAppOptM targetInstName (localRPropArgs.map some |>.push none |>.push (some self))
  let e ← synthInstance targetInstType
  pure <| some (e, args[layout.thPos]!, args[layout.stPos]!)

private def mkLocalRPropCoreAppOnLCtxFields (mod : Module) (inst : Expr) : SimpM Expr := do
  let coreFn ← Meta.mkProjection inst `core
  -- relying on `mod` to find the field variables by their
  -- "canonical names" in the local context
  let lctx ← getLCtx
  let fieldVars ← (mod.immutableComponents ++ mod.mutableComponents).mapM fun sc => do
    let nm := sc.name
    let some ldecl := lctx.findFromUserName? nm
      | throwError "unable to find local field {nm}"
    pure ldecl.toExpr
  pure <| mkAppN coreFn fieldVars

-- This `Expr → SimpM Expr` is bespoke!
private def replaceLocalRPropCore (e : Expr) (rhs? : Option (Expr → SimpM Expr)) : SimpM Simp.Step := do
  let f := e.getAppFn'
  let args := e.getAppArgs'
  unless f.isConst && args.size ≥ 4 do return .continue
  try
    let some (inst, th, st) ← getLocalRPropInst f args | return .continue
    let coreEqApp ← do
      let coreEq ← Meta.mkProjection inst `core_eq
      pure <| mkAppN coreEq #[th, st]
    let rhs ← match rhs? with
      | some rhs => rhs inst
      | none =>
        let ty ← inferType coreEqApp
        let ty ← instantiateMVars ty
        let some ⟨_, _, rhs⟩ := ty.eq? | return .continue
        pure rhs
    return .done { expr := rhs, proof? := coreEqApp }
  catch _ =>
    return .continue

/-- Replace a state predicate by its `LocalRProp.core` when the surrounding
context has already exposed the current theory/state fields.

The old version of this was a `dsimproc` and pretended the proof was `rfl`.
The replacement has the same rewrite behavior, but carries the predicate's
`core_eq` proof explicitly. -/
simproc_decl replaceLocalRPropWithCoreAppOnLCtxFields (_) := fun e => do
  replaceLocalRPropCore e <| some fun inst => do
    let mod ← getCurrentModule
    mkLocalRPropCoreAppOnLCtxFields mod inst

simproc_decl replaceLocalRPropGeneralCase (_) := fun e => do
  replaceLocalRPropCore e none

/-! ## Locality Proof Generation -/

/-- Given a `casesOn` applied up to its scrutinee, lift equality in its
constructor branch to equality of the two results at that scrutinee. -/
private def mkCasesOnEq (recursor oldBranch newBranch branchEq : Expr) : MetaM Expr := do
  let fn := recursor.getAppFn'
  let args := recursor.getAppArgs'
  let some name := fn.constName?
    | throwError "expected a structure casesOn application"
  unless isCasesOnRecursor (← getEnv) name && args.size ≥ 2 do
    throwError "expected a structure casesOn applied to its motive and scrutinee"
  let scrutineeIdx := args.size - 1
  let scrutinee := args[scrutineeIdx]!
  -- Keep the original motive for the two endpoints and eliminate with
  -- their equality as the new motive.
  let motive ← withLocalDeclD `record (← inferType scrutinee) fun record => do
    let casesOnRecord := mkAppN fn (args.set! scrutineeIdx record)
    let eq ← mkEq (mkApp casesOnRecord oldBranch) (mkApp casesOnRecord newBranch)
    mkLambdaFVars #[record] eq
  let params := args.pop.pop
  mkAppOptM name ((params ++ #[motive, scrutinee, branchEq]).map some)

/-- Construct a `LocalRProp` term for the given state definition `nm`,
including assertions, ghost relations, and ghost functions. This is done at the level of
`Expr` to avoid uncertainty introduced by, for example, the use of
`veil_exact_state` tactics. Also, this should provide more useful
error message.

This function returns the instance. Its error message shall be handled
by the caller. -/
private def Module.proveLocalityForStatePredicateCore (mod : Module) (nm : Name) (expr? : Option Expr := none) : TermElabM Expr := do
  let nmFull ← resolveGlobalConstNoOverloadCore nm
  let expr ← match expr? with
    | some expr => pure expr
    | none => pure (← getConstInfoDefn nmFull).value
  let layout ← mod.statePredicateLayout nm
  -- NOTE: This proof generator peels apart the expression shape produced by
  -- `mkVeilTerm`/assembly. The hidden invariants are:
  -- * the outer lambdas are exactly the predicate binders described by
  --   `layout.params`;
  -- * after those binders, the body is an application `(fun th st => ...) th st`
  --   (or the assembled analogue) with exactly the theory/state value args;
  -- * instantiating that function with `th` and `st` exposes a
  --   `Theory.casesOn` application whose last argument is the theory-field
  --   body;
  -- * that body exposes a `State.casesOn` application whose last argument is
  --   the state-field body;
  -- * that state-field body begins with let-bound canonical fields obtained
  --   from concrete fields through field representations.
  -- These assumptions should eventually be replaced by a systematic
  -- Parameter/layout API, or by recording a more explicit elaboration artifact.
  let inst ← lambdaTelescope expr fun xs body => do
    unless xs.size == layout.params.size do
      throwError "unexpected binder arity for state predicate {nm}, got {xs.size}, expected {layout.params.size}"
    let f := body.getAppFn'
    let [th, st] := body.getAppArgs'.toList
      | throwError "unexpected shape of state predicate {nm}: unable to extract theory and state arguments"
    let f := f.betaRev #[st, th] (useZeta := true)
    -- `f` should be like `Theory.casesOn ...`
    let .app theoryRecursor theoryCasesOnBody := f
      | throwError "unexpected shape of state predicate {f}: expected an application with Theory.casesOn as the function"
    lambdaTelescope theoryCasesOnBody fun theoryFields theoryBody => do
      -- `body` should be like `State.casesOn ...`
      let stateCasesApp := theoryBody
      let .app stateRecursor stateCasesOnBody := stateCasesApp
        | throwError "unexpected shape of state predicate {stateCasesApp}: expected an application with State.casesOn as the function"
      lambdaTelescope stateCasesOnBody fun stateFieldsConc body => do
        -- now, `body` should be the actual body of the predicate
        letBoundedTelescope body (.some stateFieldsConc.size) fun stateFields body => do
          let simplifyBody : Simp.Simplifier :=
            Simp.simp #[``Veil.Util.neutralizeDecidableInstWithExpectedType]
              |>.andThen (Simp.simp #[``replaceLocalTheoryPropWithCoreAppOnLCtxFields,
                ``replaceLocalRPropWithCoreAppOnLCtxFields])
          let bodyResult ← simplifyBody body
          -- Construct `core` independently from the simplified leaf body. In
          -- The canonical state fields are let-bound in the peeled expression,
          -- so re-declare them as ordinary locals before abstracting the `core`.
          let stateFieldDecls ← stateFields.mapM fun f => do
            let decl ← f.fvarId!.getDecl
            pure (decl.userName, decl.type)
          let core ← withLocalDeclsDND stateFieldDecls fun stateFieldsPlain => do
            mkLambdaFVars (theoryFields ++ stateFieldsPlain)
              (bodyResult.expr.replaceFVars stateFields stateFieldsPlain)
          trace[veil.debug] "core for LocalRProp instance of {nm}: {core}"
          let targetInstName ← resolveGlobalConstNoOverloadCore localRPropTCName
          let some ctor := getNonRecStructureCtor? (← getEnv) targetInstName
            | throwError "unexpected error: unable to find constructor for {localRPropTCName}"
          let ctorArgs ← do
            -- This mirrors `getLocalRPropInst`: `LocalRProp` is parameterized
            -- by the module-parameter prefix, followed by the state predicate
            -- with its theory/state arguments abstracted away.
            unless mod.parameters.size ≤ xs.size do
              throwError "unexpected module-parameter prefix while building LocalRProp instance for {nm}"
            let localRPropArgs := xs.take mod.parameters.size
            let self ← mkStatePredicateSelf (.inl nmFull) xs layout
            pure (localRPropArgs.map some |>.push none |>.push (some self))
          -- Eliminate the theory and state records pointwise. In the
          -- constructor branch the goal reduces to the simplifier's equality.
          let coreEq ← do
            let stateLetExpr ← mkLetFVars stateFields bodyResult.expr (usedLetOnly := false) (generalizeNondepLet := false)
            let stateLetProof ← mkLetFVars stateFields (← bodyResult.getProof) (usedLetOnly := false) (generalizeNondepLet := false)
            let stateAltExpr ← mkLambdaFVars stateFieldsConc stateLetExpr (generalizeNondepLet := false)
            let stateAltProof ← mkLambdaFVars stateFieldsConc stateLetProof (generalizeNondepLet := false)
            let stateAppProof ← mkCasesOnEq stateRecursor stateCasesOnBody stateAltExpr stateAltProof
            let theoryAltExpr ← mkLambdaFVars theoryFields (mkApp stateRecursor stateAltExpr)
            let theoryAltProof ← mkLambdaFVars theoryFields stateAppProof
            let fullProof ← mkCasesOnEq theoryRecursor theoryCasesOnBody theoryAltExpr theoryAltProof
            mkLambdaFVars #[th, st] fullProof
          let inst ← Meta.mkAppOptM ctor.name (ctorArgs |>.push (some core) |>.push (some coreEq))
          mkLambdaFVars xs inst (usedOnly := true)
  check inst
  let inst ← instantiateMVars inst
  trace[veil.debug] "LocalRProp instance for {nm}: {inst}"
  return inst

private structure LocalAbstractStateConversion where
  signature : Expr
  body : Expr

private initialize localAbstractStateConversions : EnvExtension (NameMap LocalAbstractStateConversion) ←
  registerEnvExtension (pure {})

/-- Reuse elaboration of the fieldwise conversion for predicates in the same
file. Abstract over the module binders before caching so each predicate can
instantiate the conversion with its own locals. -/
private def Module.getLocalAbstractStateConversion (mod : Module) (params : Array Expr)
    (sort : Term) (stateType abstractStateType : Expr) : TermElabM Expr := do
  let signature ← mkForallFVars params (← mkArrow stateType abstractStateType)
  if let some cached := (localAbstractStateConversions.getState (← getEnv)).find? mod.name then
    if cached.signature == signature then
      -- Preserve the fieldwise term in the statement visible to callers.
      return cached.body.beta params
  let conversion ← mod.toAbstractStateFun sort stateType abstractStateType
  let body ← mkLambdaFVars params conversion
  unless signature.hasFVar || signature.hasMVar || body.hasFVar || body.hasMVar do
    modifyEnv fun env => localAbstractStateConversions.modifyState env fun cache =>
      cache.insert mod.name { signature, body }
  return conversion

private def Module.defineLocalAbstractEqForStatePredicate (mod : Module) (nm : Name) : TermElabM Unit := do
  let nmFull ← resolveGlobalConstNoOverloadCore nm
  let layout ← mod.statePredicateLayout nm
  let info ← getConstInfoDefn nmFull
  -- Build, for a state predicate `p`, the theorem
  --
  --   p ... th st = p ... (readFrom th) (toAbstractState (getFrom st)).
  --
  -- The proof does not unfold `p` directly. Instead, it uses the already
  -- generated `LocalRProp.core_eq` on the generic side and on the
  -- abstract-state side, then checks that the two `core` applications match.
  lambdaTelescope info.value fun xs _ => do
    unless xs.size == layout.params.size do
      throwError "defineLocalAbstractEqForStatePredicate: unexpected binder arity for {nm}, got {xs.size}, expected {layout.params.size}"
    unless mod.parameters.size ≤ layout.params.size do
      throwError "defineLocalAbstractEqForStatePredicate: malformed layout for {nm}"
    let th := xs[layout.thPos]!
    let st := xs[layout.stPos]!
    -- The left-hand side is evaluated in the original reader/state.  The
    -- right-hand side lives in the concrete module theory/state obtained from
    -- `readFrom`/`getFrom`; the concrete state is immediately re-packed as the
    -- abstract `State FieldAbstractType`.
    let readFromArg ← mkAppM ``readFrom #[th]
    let getFromArg ← mkAppM ``getFrom #[st]
    let theoryType ← inferType readFromArg >>= instantiateMVars
    let stateType ← inferType getFromArg >>= instantiateMVars
    let (abstractStateSortTerm, abstractStateSortExpr, abstractStateTypeExpr) ← mod.getAbstractStateRelated stateType
    let funExpr ← mod.getLocalAbstractStateConversion (xs.take mod.parameters.size)
      abstractStateSortTerm stateType abstractStateTypeExpr
    let targetState ← Core.betaReduce <| mkApp funExpr getFromArg
    let (stateTypeTarget, stateSortTarget?) := (abstractStateTypeExpr, some abstractStateSortExpr)
    -- Translate arguments from the generic declaration into the target
    -- abstract-state declaration.  Explicit theory/state binders are replaced
    -- by the supplied `thArg`/`stArg`; module typeclass arguments and
    -- `Decidable` parameters may be omitted so elaboration can synthesize the
    -- right instances under `classical`.
    let specializeArg (thArg stArg : Expr) (p : Parameter) (v : Expr) : TermElabM (Option Expr) := do
      match p.kind with
      | .theoryArg => pure (some thArg)
      | .stateArg => pure (some stArg)
      | _ =>
        match stateSortTarget? with
        | some stateSort => specializeArgForStateAbstract p v theoryType stateTypeTarget stateSort
        | none => specializeArgForStateχ p v theoryType stateTypeTarget
    let specializeArgs (params : Array Parameter) (args : Array Expr) (thArg stArg : Expr)
        : TermElabM (Array (Option Expr)) := do
      unless params.size == args.size do
        throwError "defineLocalAbstractEqForStatePredicate: parameter/argument length mismatch for {nm}"
      params.zipWithM (bs := args) fun p v =>
        specializeArg thArg stArg p v
    -- Construct the theorem statement directly from full applications of the
    -- definition. Separately construct the `ρ → σ → α` arguments needed to
    -- synthesize the generic and abstract-state `LocalRProp` instances.
    let lhs ← mkAppOptM nmFull (xs.map some)
    let targetFullArgs ← specializeArgs layout.params xs readFromArg targetState
    let rhs ← Tactic.classical <| mkAppOptM nmFull targetFullArgs
    let postGeneric ← mkStatePredicateSelf (.inl nmFull) xs layout
    let postTarget ← do
      let thName ← mkFreshUserName `th
      let stName ← mkFreshUserName `st
      -- Rebuild the target definition under fresh target-world theory/state
      -- variables so the result has type `targetTheory → targetState → α`.
      withLocalDeclsDND #[(thName, theoryType.consumeMData), (stName, stateTypeTarget.consumeMData)] fun ldecls => do
        let targetSelfArgs ← specializeArgs layout.params xs ldecls[0]! ldecls[1]!
        let targetSelfApp ← Tactic.classical <| mkAppOptM nmFull targetSelfArgs
        mkLambdaFVarsWithAppSuffixEta ldecls targetSelfApp
    -- Synthesize the two locality instances:
    --   genericInst : LocalRProp postGeneric
    --   targetInst  : LocalRProp postTarget
    --
    -- `LocalRProp` itself is parameterized only by the module-parameter
    -- prefix, so this mirrors the prefix invariant used by `getLocalRPropInst`.
    let localRPropName ← resolveGlobalConstNoOverloadCore localRPropTCName
    let localRPropArgs := xs.take mod.parameters.size
    let genericInstType ← mkAppOptM localRPropName (localRPropArgs.map some |>.push none |>.push (some postGeneric))
    let genericInst ← synthInstance genericInstType
    let targetLocalRPropArgs ← specializeArgs mod.parameters localRPropArgs readFromArg targetState
    let targetInstType ← Tactic.classical <| mkAppOptM localRPropName (targetLocalRPropArgs.push none |>.push (some postTarget))
    let targetInst ← Tactic.classical <| synthInstance targetInstType
    -- The two `core_eq` fields give:
    --
    --   lhs = genericCore
    --   rhs = targetCore
    --
    -- If the predicate is truly local, the cores are definitionally equal
    -- after neutralizing `Decidable` instances.  Transitivity then yields the
    -- requested `lhs = rhs`.
    let genericCoreEq ← Meta.mkProjection genericInst `core_eq
    let targetCoreEq ← Meta.mkProjection targetInst `core_eq
    let genericProof := mkAppN genericCoreEq #[th, st]
    let targetProof := mkAppN targetCoreEq #[readFromArg, targetState]
    let genericProofType ← inferType genericProof >>= instantiateMVars
    let some (_, _, genericCore) := genericProofType.eq?
      | throwError "defineLocalAbstractEqForStatePredicate: expected equality proof for generic core, got{indentExpr genericProofType}"
    let targetProofType ← inferType targetProof >>= instantiateMVars
    let some (_, _, targetCore) := targetProofType.eq?
      | throwError "defineLocalAbstractEqForStatePredicate: expected equality proof for target core, got{indentExpr targetProofType}"
    let coreProof ←
      match ← isDefEqModuloDecidableInstances genericCore targetCore with
      | some none => mkEqRefl genericCore
      | some (some proof) => pure proof
      | none =>
        throwError m!"defineLocalAbstractEqForStatePredicate: core mismatch for {nm}\n  generic: {genericCore}\n  target: {targetCore}"
    let proof ← mkEqTrans genericProof coreProof
    let proof ← mkEqTrans proof (← mkEqSymm targetProof)
    let eqStatement ← mkEq lhs rhs
    let eqStatement ← instantiateMVars $ ← mkForallFVars xs eqStatement
    let proof ← instantiateMVars $ ← mkLambdaFVars xs proof
    let _ ← addVeilTheorem (toLocalAbstractEqName nm) eqStatement proof

def Module.tryDefineLocalAbstractEqForStatePredicate (mod : Module) (nm : Name) (stx : Syntax) : TermElabM Unit := do
  try
    mod.defineLocalAbstractEqForStatePredicate nm
  catch ex =>
    logWarningAt stx m!"unable to generate local abstract equality for state predicate {nm}: {ex.toMessageData}"

/-! ## Local VC Helper Theorem -/

/-- Syntax bundle for one group of exposed state fields in a generated local VC
helper theorem.

The same state fields are needed in three related shapes: binders for the
field-level local obligation, a structure literal for abstract transition/WP
arguments, and a `rcases` pattern plus canonicalized arguments for destructing a
concrete `getFrom` during the proof. -/
private structure LocalVCStateFieldView where
  binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  args : Array Ident
  struct : Term
  concArgs : Array Ident
  pat : TSyntax `rcasesPat
  coreArgs : Array Term

/-- Shared syntax bundle for the generated WP/TR local VC helper theorems.

This contains only the common plumbing: module parameters, the abstract
theory/state types, theory-field exposure, core predicate types, and the RHS
templates used by `hAssu`/`hPre`.  The WP/TR-specific premises and proof scripts
remain in their own theorem generators. -/
private structure LocalVCTheoremContext where
  params : Array Parameter
  binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  paramArgs : Array Term
  abstractStateSortTerm : Term
  abstractStateTypeTerm : Term
  theoryTy : Term
  assuCoreType : Term
  stateCoreType : Term
  theoryFieldBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)
  theoryFieldArgs : Array Ident
  theoryStruct : Term
  theoryFieldPat : TSyntax `rcasesPat
  assuRhs : Term
  preRhs : Term

/-- One exposed state view for local VC helper theorems.

`binderSuffix` names the fields quantified in the local obligation, while
`concSuffix` names the fields produced by destructing a concrete `getFrom`.
`coreArgs` canonicalizes those concrete fields with `FieldRepresentation.get`. -/
private def Module.mkLocalVCStateFieldView (mod : Module)
    (binderSuffix concSuffix : String) : TermElabM LocalVCStateFieldView := do
  let binders ← mod.mutableComponents.mapM fun (sc : StateComponent) => do
    `(bracketedBinder| ($(Lean.mkIdent (appendNameSuffix sc.name binderSuffix)) : $(← sc.typeStx)))
  let args := mod.mutableComponents.map fun (sc : StateComponent) =>
    Lean.mkIdent (appendNameSuffix sc.name binderSuffix)
  let struct ← `(term| ⟨$[$args],*⟩)
  let concArgs := mod.mutableComponents.map fun sc =>
    Lean.mkIdent (appendNameSuffix sc.name concSuffix)
  let pat ← `(rcasesPat| ⟨$[$concArgs:ident],*⟩)
  let coreArgs ← concArgs.mapM fun f =>
    `(term| ($fieldRepresentation _).$(mkIdent `get) $f:ident)
  pure { binders, args, struct, concArgs, pat, coreArgs }
where
  appendNameSuffix (n : Name) (suffix : String) : Name :=
    if suffix == "" then n else n.appendAfter suffix

/-- Shared syntax context for WP/TR local VC helper theorems.

This deliberately stops before the payload-specific part: WP still owns its
`hWp`/`pred` shape, and TR still owns its `hTr`/two-state shape.  The shared
part is the stable plumbing: module binders, abstract-state type, theory field
view, and the assumption/precondition core RHS templates. -/
private def Module.mkLocalVCTheoremContext (mod : Module)
    (assuCore preCore th st : Ident) : TermElabM LocalVCTheoremContext := do
  let params := mod.parameters
  let paramBinders ← params.mapM (·.binder)
  -- The generated local helper theorems are applied by tactics using the
  -- concrete VC pieces.  Keeping module parameters implicit avoids reflecting
  -- over this prefix in every tactic.
  let binders ← paramBinders.mapM mkImplicitBinder
  let paramArgs ← params.mapM (·.arg)
  let sortIdents ← mod.uninterpretedParamIdents
  let abstractStateSortTerm ← `($fieldAbstractDispatcher $sortIdents*)
  let abstractStateTypeTerm ← `($stateIdent $abstractStateSortTerm)
  let theoryTy ← `($theoryIdent $sortIdents*)
  let prop ← `(term| Prop)
  let theoryFieldTypes ← mod.immutableComponents.mapM (·.typeStx)
  let stateFieldTypes ← mod.mutableComponents.mapM (·.typeStx)
  let assuCoreType ← mkArrowStx theoryFieldTypes.toList (some prop)
  let stateCoreType ← mkArrowStx (theoryFieldTypes ++ stateFieldTypes).toList (some prop)
  let theoryFieldBinders ← mod.immutableComponents.mapM fun (sc : StateComponent) => do
    `(bracketedBinder| ($(Lean.mkIdent sc.name) : $(← sc.typeStx)))
  let theoryFieldArgs := mod.immutableComponents.map fun (sc : StateComponent) => Lean.mkIdent sc.name
  let theoryStruct ← `(term| ⟨$[$theoryFieldArgs],*⟩)
  let theoryFieldPat ← `(rcasesPat| ⟨$[$theoryFieldArgs:ident],*⟩)
  let assuRhs ←
    mod.withTheoryAndStateTermTemplate [(.theory, th, true)] (some prop) (fun theoryFields _ =>
      `($assuCore $theoryFields*))
  let preRhs ←
    mod.withTheoryAndStateTermTemplate [(.theory, th, true), (.state .none "_conc", st, true)] (some prop) (fun theoryFields stateFields =>
      `($preCore $theoryFields* $stateFields*))
  pure {
    params, binders, paramArgs, abstractStateSortTerm, abstractStateTypeTerm,
    theoryTy, assuCoreType, stateCoreType, theoryFieldBinders, theoryFieldArgs,
    theoryStruct, theoryFieldPat, assuRhs, preRhs
  }

/-- Generate the hidden theorem used by the local WP tactic.

The theorem keeps the public VC shape unchanged:

```lean
act.meetsSpecificationIfSuccessfulAssuming assu pre post
```

but its premise is a field-exposed core obligation.  The three equality
hypotheses connect arbitrary VC assumptions, precondition, and action WP to
their local forms.  The WP equality is intentionally shaped like the generated
`wp_local_eq` theorem: the postcondition is handled by a `LocalRProp` instance,
not by an additional hand-written `postCore`/`wpCore`.

Since this is an implication theorem, the core side does not need to remember
equations relating fields back to the original theory/state arguments; after
applying it, the tactic can simply intro the theory/state fields and continue
with the local/core goal.
-/
def Module.defineMeetsSpecificationIfSuccessfulAssumingLocalTheorem (mod : Module) :
    TermElabM Command := do
  let [mode, act, assu, pre, post, pred, postLocal, assuCore, preCore,
    hAssu, hPre, hWp, hLocal, handler, u, th, st, thAbs, stAbs, hpre] :=
    [`mode, `act, `assu, `pre, `post, `pred, `localRPropTC, `assuCore, `preCore,
      `hAssu, `hPre, `hWp, `hLocal, `handler, `u, `th, `st, `th_abs, `st_abs, `hpre].map mkVeilImplementationDetailIdent
    | unreachable!
  let ctx ← mod.mkLocalVCTheoremContext assuCore preCore th st
  let stateView ← mod.mkLocalVCStateFieldView "" "_conc"
  let {
    params := _, binders, paramArgs, abstractStateSortTerm,
    abstractStateTypeTerm, theoryTy, assuCoreType, stateCoreType,
    theoryFieldBinders, theoryFieldArgs, theoryStruct, theoryFieldPat,
    assuRhs, preRhs
  } := ctx
  let {
    binders := stateFieldBinders, args := stateFieldArgs,
    struct := stateStruct, concArgs := _, pat := stateFieldPat,
    coreArgs := stateCoreArgs
  } := stateView
  let predTy ← do
    let intToProp ← `($(mkIdent ``Int) → Prop)
    let veilSpecMUnit ← `($(mkIdent ``VeilSpecM) $theoryTy $abstractStateTypeTerm $(mkIdent ``Unit))
    `($intToProp → $veilSpecMUnit)
  -- This is the post term used by `wp_local_eq`: the concrete `post` is
  -- evaluated through its `LocalRProp.core` on abstract-state fields.
  let postLocalTerm ← do
    let postLocalCore ← `($postLocal.$(mkIdent `core))
    let body ← mod.withTheoryAndStateTermTemplate
      [(.theory, thAbs, false), (.state .none .none, stAbs, false)]
      (some (← `(term| Prop)))
      (fun theoryFields stateFields =>
        pure <| Syntax.mkApp postLocalCore (theoryFields ++ stateFields))
      (stateSortTerm := some abstractStateSortTerm)
      (stateView := .abstract)
    `(term| fun $u $thAbs $stAbs => $body)
  let hLocalType ← do
    -- `hLocal` is the obligation the tactic should leave behind after applying
    -- this theorem: fields are exposed, assumptions/preconditions are cores,
    -- and the WP side is the abstract RHS supplied by `wp_local_eq`.
    -- Fresh names: the fields are bound by their own names around this body.
    let has ← Lean.mkIdent <$> mkFreshUserName `has ; let hinv ← Lean.mkIdent <$> mkFreshUserName `hinv
    let body ← `(term|
      ∀ ($has : $assuCore $theoryFieldArgs*)
        ($hinv : $preCore $theoryFieldArgs* $stateFieldArgs*),
      $pred $handler $postLocalTerm $theoryStruct $stateStruct)
    let fieldBinders := theoryFieldBinders ++ stateFieldBinders
    if fieldBinders.isEmpty then
      pure body
    else
      `(term| ∀ $fieldBinders*, $body)
  -- The abstract state on the RHS of `wp_local_eq`, built the same way as the
  -- action-side `declareTransitionWeakeningLemma`.
  let absSt ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $st)) abstractStateSortTerm
  let hLocalArgs := theoryFieldArgs ++ stateCoreArgs
  let hTh := mkVeilImplementationDetailIdent `hth
  let hSt := mkVeilImplementationDetailIdent `hst
  `(command|
    theorem $localMeetsSpecificationIfSuccessfulAssuming $[$binders]*
        {$mode : $(mkIdent ``Mode)}
        {$act : $(mkIdent ``VeilM) $mode $environmentTheory $environmentState $(mkIdent ``Unit)}
        {$assu : $environmentTheory → Prop}
        {$pre : $(mkIdent ``SProp) $environmentTheory $environmentState}
        {$post : $(mkIdent ``SProp) $environmentTheory $environmentState}
        [$postLocal : @$localRPropTC $paramArgs* Prop $post]
        {$pred : $predTy}
        ($handler : $(mkIdent ``Int) → Prop)
        ($assuCore : $assuCoreType)
        ($preCore : $stateCoreType)
        ($hAssu : ∀ ($th : $environmentTheory), $assu $th = $assuRhs)
        ($hPre : ∀ ($th : $environmentTheory) ($st : $environmentState), $pre $th $st = $preRhs)
        ($hWp : ∀ ($handler : $(mkIdent ``Int) → Prop) ($th : $environmentTheory) ($st : $environmentState),
          [IgnoreEx $handler| $(mkIdent ``wp) $act (fun _ => $post) $th $st] =
            $pred $handler $postLocalTerm ($(mkIdent ``readFrom) $th) $absSt)
        ($hLocal : $hLocalType) :
        [IgnoreEx $handler| $(mkIdent ``triple)
          (fun $th $st => $assu $th ∧ $pre $th $st)
          $act
          (fun _ => $post)] := by
      unfold $(mkIdent ``triple)
      dsimp -$(mkIdent `failIfUnchanged) only
      intro $th:ident $st:ident $hpre:ident
      rw [$hWp:ident $handler:ident $th:ident $st:ident]
      rw [$hAssu:ident $th:ident, $hPre:ident $th:ident $st:ident] at $hpre:ident
      -- Expose fields from the generic reader/state. This is the theorem-level
      -- counterpart of the old `concretize` step; because the theorem is only
      -- an implication, no field/state equality hypotheses need to survive.
      unhygienic rcases $hTh:ident : $(mkIdent ``readFrom) $th:ident with $theoryFieldPat
      unhygienic rcases $hSt:ident : $(mkIdent ``getFrom) $st:ident with $stateFieldPat
      -- `rcases h : e` records equations for the exposed structures. Some
      -- occurrences are rewritten by `rcases` itself; these `try rw` calls
      -- clean up the remaining projections without requiring every occurrence
      -- to still be present.
      try rw [$hTh:ident] at $hpre:ident
      try rw [$hTh:ident]
      try rw [$hSt:ident] at $hpre:ident
      try rw [$hSt:ident]
      -- Reduce the freshly exposed `casesOn` wrappers and the field
      -- representation lets before applying the field-core obligation.
      dsimp at $hpre:ident ⊢
      exact $hLocal $hLocalArgs* ($(mkIdent ``And.left) $hpre) ($(mkIdent ``And.right) $hpre))

/-- Lift preservation of one clause on the action's already-extracted abstract WP.
The frame tactic supplies only two lambdas: a projection from the pre-state
invariants and a proof returning the unchanged clause under the action's guards. -/
def Module.defineFrameTheorem (mod : Module) : TermElabM Command := do
  let rd := mkVeilImplementationDetailIdent `rd
  let st := mkVeilImplementationDetailIdent `st
  let state ← mod.mkLocalVCStateFieldView "" "_conc"
  let args ← mod.parameters.mapM (·.arg)
  let binders ← (← mod.parameters.mapM (·.binder)).mapM mkImplicitBinder
  let theoryArgs := mod.immutableComponents.map (fun sc => Lean.mkIdent sc.name)
  let theoryBinders ← mod.immutableComponents.mapM fun sc => do
    `(bracketedBinder| ($(Lean.mkIdent sc.name) : $(← sc.typeStx)))
  let fields := theoryBinders ++ state.binders
  let fieldArgs := theoryArgs ++ state.args
  let sorts ← mod.uninterpretedParamIdents
  let abs ← `($fieldAbstractDispatcher $sorts*)
  let predType ← `((Int → Prop) → $(mkIdent ``VeilSpecM) ($theoryIdent $sorts*) ($stateIdent $abs) Unit)
  let postCore ← mod.withTheoryAndStateTermTemplate
    [(.theory, rd, false), (.state .none .none, st, false)] (some (← `(Prop)))
    (fun t s => `(localPost.core $t* $s*)) (stateSortTerm := some abs) (stateView := .abstract)
  let postFn ← `(fun (_ : Unit) $rd:ident $st:ident => $postCore)
  let absSt ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $st)) abs
  let localGoal ← `(localPost.core $fieldArgs* → pred (fun _ => True) $postFn ⟨$[$theoryArgs],*⟩ $(state.struct))
  let localGoal ← if fields.isEmpty then pure localGoal else `(∀ $fields*, $localGoal)
  let name := mkIdent frameTheoremName
  `(command|
    theorem $name $binders*
        {act : $(mkIdent ``VeilM) .external $environmentTheory $environmentState Unit}
        {assu : $environmentTheory → Prop} {pre post : $(mkIdent ``SProp) $environmentTheory $environmentState}
        [localPost : @$localRPropTC $args* Prop post] {pred : $predType}
        (extract : ∀ ($rd : $environmentTheory) ($st : $environmentState), pre $rd $st → post $rd $st)
        (hwp : ∀ ($rd : $environmentTheory) ($st : $environmentState),
          [DemonSucc| $(mkIdent ``wp) act (fun _ => post) $rd $st] =
            pred (fun _ => True) $postFn ($(mkIdent ``readFrom) $rd) $absSt)
        (keep : $localGoal) :
        $(mkIdent ``VeilM.meetsSpecificationIfSuccessfulAssuming) act assu pre post := by
      intro $rd:ident $st:ident hp
      rw [hwp]
      have h := (localPost.core_eq $rd $st).mp (extract $rd $st hp.2)
      cases ht : $(mkIdent ``readFrom) $rd with
      | mk $[$theoryArgs:ident]* =>
        cases hs : $(mkIdent ``getFrom) $st with
        | mk $[$(state.concArgs):ident]* =>
          rw [ht, hs] at h
          exact keep $theoryArgs* $(state.coreArgs)* h)

/-- Generate the hidden theorem used by the local TR tactic.

This is the transition analogue of
`__veil_meetsSpecificationIfSuccessfulAssuming_local`.  It keeps the public TR
VC shape unchanged:

```lean
tr.meetsSpecificationIfSuccessfulAssuming assu pre post
```

but changes the proof obligation into a field-exposed one.  The assumptions and
precondition still use the same `core_simplified` equalities as the WP helper;
the WP equality premise is replaced by `hTr`, which connects the concrete
transition to an abstract-state transition predicate.  This first version is
intentionally copied from the WP helper instead of factored, so the two theorem
shapes can be inspected side by side while the TR tactic is being developed. -/
def Module.defineTransitionMeetsSpecificationIfSuccessfulAssumingLocalTheorem (mod : Module) :
    TermElabM Command := do
  let [tr, assu, pre, post, trAbs, postLocal, assuCore, preCore,
    hAssu, hPre, hTr, hLocal, th, st, stNext, hpre, htr, htrAbs] :=
    [`tr, `assu, `pre, `post, `trAbs, `localRPropTC, `assuCore, `preCore,
      `hAssu, `hPre, `hTr, `hLocal, `th, `st, `st_next, `hpre, `htr, `htr_abs].map mkVeilImplementationDetailIdent
    | unreachable!
  let ctx ← mod.mkLocalVCTheoremContext assuCore preCore th st
  let preStateView ← mod.mkLocalVCStateFieldView "_pre" "_pre_conc"
  let postStateView ← mod.mkLocalVCStateFieldView "_post" "_post_conc"
  let {
    params := _, binders, paramArgs, abstractStateSortTerm,
    abstractStateTypeTerm, theoryTy, assuCoreType, stateCoreType,
    theoryFieldBinders, theoryFieldArgs, theoryStruct, theoryFieldPat,
    assuRhs, preRhs
  } := ctx
  let {
    binders := preStateFieldBinders, args := preStateFieldArgs,
    struct := preStateStruct, concArgs := _, pat := preStateFieldPat,
    coreArgs := preStateCoreArgs
  } := preStateView
  let {
    binders := postStateFieldBinders, args := postStateFieldArgs,
    struct := postStateStruct, concArgs := _, pat := postStateFieldPat,
    coreArgs := postStateCoreArgs
  } := postStateView
  let hLocalType ← do
    -- This is the TR-side local obligation: after fields are exposed, the user
    -- receives core assumptions, a core precondition, and the abstract
    -- transition fact, and must prove the postcondition core on the next state.
    -- Fresh names: the fields are bound by their own names around this body.
    let has ← Lean.mkIdent <$> mkFreshUserName `has ; let hinv ← Lean.mkIdent <$> mkFreshUserName `hinv
    let postLocalCore ← `($postLocal.$(mkIdent `core))
    let body ← `(term|
      ∀ ($has : $assuCore $theoryFieldArgs*)
        ($hinv : $preCore $theoryFieldArgs* $preStateFieldArgs*)
        ($htrAbs : $trAbs $theoryStruct $preStateStruct $postStateStruct),
      $postLocalCore $theoryFieldArgs* $postStateFieldArgs*)
    let fieldBinders := theoryFieldBinders ++ preStateFieldBinders ++ postStateFieldBinders
    if fieldBinders.isEmpty then
      pure body
    else
      `(term| ∀ $fieldBinders*, $body)
  -- `hTr` talks about the same abstract-state view that `tr_abstract` uses:
  -- read the theory from `th`, abstract the current state, and abstract the
  -- next state.
  let absSt ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $st)) abstractStateSortTerm
  let absStNext ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $stNext)) abstractStateSortTerm
  let hLocalArgs := theoryFieldArgs ++ preStateCoreArgs ++ postStateCoreArgs
  let postLocalCoreEq ← do
    let coreEq ← `($postLocal.$(mkIdent `core_eq))
    `($coreEq $th $stNext)
  let postLocalCoreEqRule ← `(Lean.Parser.Tactic.rwRule| $postLocalCoreEq:term)
  let hTh := mkVeilImplementationDetailIdent `hth
  let hSt := mkVeilImplementationDetailIdent `hst
  let hStNext := mkVeilImplementationDetailIdent `hst_next
  `(command|
    theorem $localTransitionMeetsSpecificationIfSuccessfulAssuming $[$binders]*
        {$tr : $(mkIdent ``Transition) $environmentTheory $environmentState}
        {$assu : $environmentTheory → Prop}
        {$pre : $(mkIdent ``SProp) $environmentTheory $environmentState}
        {$post : $(mkIdent ``SProp) $environmentTheory $environmentState}
        [$postLocal : @$localRPropTC $paramArgs* Prop $post]
        {$trAbs : $(mkIdent ``Transition) $theoryTy $abstractStateTypeTerm}
        ($assuCore : $assuCoreType)
        ($preCore : $stateCoreType)
        ($hAssu : ∀ ($th : $environmentTheory), $assu $th = $assuRhs)
        ($hPre : ∀ ($th : $environmentTheory) ($st : $environmentState), $pre $th $st = $preRhs)
        ($hTr : ∀ ($th : $environmentTheory) ($st : $environmentState) ($stNext : $environmentState),
          $tr $th $st $stNext →
            $trAbs ($(mkIdent ``readFrom) $th) $absSt $absStNext)
        ($hLocal : $hLocalType) :
        $(mkIdent ``Transition.meetsSpecificationIfSuccessfulAssuming)
          $tr
          $assu
          $pre
          $post := by
      unfold $(mkIdent ``Transition.meetsSpecificationIfSuccessfulAssuming)
        $(mkIdent ``Transition.meetsSpecificationIfSuccessful)
        $(mkIdent ``Transition.triple)
      intro $th:ident $st:ident $stNext:ident $hpre:ident $htr:ident
      have $htrAbs:ident := $hTr:ident $th:ident $st:ident $stNext:ident $htr:ident
      rw [$hAssu:ident $th:ident, $hPre:ident $th:ident $st:ident] at $hpre:ident
      -- Unlike the WP helper, the TR goal still has the public postcondition
      -- as its conclusion.  Rewrite it through the supplied `LocalRProp`
      -- instance before exposing the next-state fields.
      rw [$postLocalCoreEqRule]
      -- Expose theory, pre-state, and post-state fields.  This is the TR
      -- version of the theorem-level concretization step used by the WP helper.
      unhygienic rcases $hTh:ident : $(mkIdent ``readFrom) $th:ident with $theoryFieldPat
      unhygienic rcases $hSt:ident : $(mkIdent ``getFrom) $st:ident with $preStateFieldPat
      unhygienic rcases $hStNext:ident : $(mkIdent ``getFrom) $stNext:ident with $postStateFieldPat
      -- Clean up the abstract-transition hypothesis and the core precondition
      -- after the `rcases` equations.  These are `try` rewrites for the same
      -- reason as in the WP helper: `rcases` may already have rewritten some
      -- occurrences.
      try rw [$hTh:ident] at $hpre:ident
      try rw [$hTh:ident] at $htrAbs:ident
      try rw [$hTh:ident]
      try rw [$hSt:ident] at $hpre:ident
      try rw [$hSt:ident] at $htrAbs:ident
      try rw [$hSt:ident]
      try rw [$hStNext:ident] at $htrAbs:ident
      try rw [$hStNext:ident]
      dsimp at $hpre:ident $htrAbs:ident ⊢
      exact $hLocal $hLocalArgs*
        ($(mkIdent ``And.left) $hpre)
        ($(mkIdent ``And.right) $hpre)
        $htrAbs)

/-! ## Instance Registration -/

/-- Prove locality for the state predicate `nm`, and register
the corresponding `LocalRProp` instance in the module. Any error
will be caught and logged as a warning. -/
def Module.proveLocalityForStatePredicate (mod : Module) (nm : Name) (stx : Syntax) (expr? : Option Expr := none) : TermElabM Unit := do
  try
    let inst ← mod.proveLocalityForStatePredicateCore nm expr?
    let attrs ← do
      let tmp ← `(Parser.Term.attrInstance| scoped instance)
      elabAttrs (#[tmp])
    -- The core may use classical `Decidable` instances. It is a proof artifact;
    -- execution still uses the original ghost definition and its instances.
    let instName ← addVeilDefinition (generateLocalRPropInstName nm) inst (compile := false)
      (attr := #[{ name := `instance_reducible }, { name := `veil_generated_local_rprop }] ++ attrs)
    modifyEnv (addNoncomputable · instName)
  catch ex =>
    logWarningAt stx m!"unable to prove locality for state predicate {nm}: {ex.toMessageData}"
where
  -- Preserve the declaration name: capitalizing it would make `A`
  -- and `a` generate the same instance name.
  generateLocalRPropInstName (nm : Name) : Name :=
    nm ++ `instLocalRProp

/-! ## Simplified LocalRProp for Assembled Definitions -/

-- NOTE: There are two ways to use this pre-simplification.
-- One is to store the simplified result as an instance and rely on the
-- instance resolution to use it, the other is to directly save the simplified
-- result as a theorem and use it in the proof. Here, we use the latter.

private def normalizeLocalRPropCore (core : Expr) : TermElabM Meta.Simp.Result := do
  let labels ← (Simp.dsimp #[``reduceStateLabelDomainCodomainDsimproc]) core
  let projections ← (Simp.dsimp #[`nextSimp]) labels.expr
  (evalOpenClassical ∘ Simp.simp #[`invSimp, `smtSimp]) projections.expr

private def saveNormalizedLocalRPropCore (nm : Name) (params : Array Expr)
    (core : Meta.Simp.Result) : TermElabM Name := do
  let value ← instantiateMVars (← mkLambdaFVars params core.expr)
  addVeilDefinition (toCoreSimplifiedName nm) value

/-- Use the named simplified core on the right-hand side, so the verification
tactics can use the theorem to determine the shared field predicate. -/
private def saveNormalizedLocalRPropEq (nm coreName : Name) (params args : Array Expr)
    (lhs templateRhs templateCore rawProof : Expr) (core : Meta.Simp.Result) : TermElabM Unit := do
  let coreApp ← mkAppOptM coreName (params.map some)
  let rhsAbs ← Meta.kabstract templateRhs templateCore
  let rhsFun := Expr.lam `_a (← inferType templateCore) rhsAbs BinderInfo.default
  let rhs ← (Simp.dsimp #[]) (rhsAbs.instantiate1 coreApp)
  let congrProof ← mkCongrArg rhsFun (← core.getProof)
  let eqProof ← mkEqTrans rawProof congrProof
  let binders := params ++ args
  withImplicitBinderInfos params do
    let eqStatement ← instantiateMVars (← mkForallFVars binders (← mkEq lhs rhs.expr))
    let eqProof ← instantiateMVars (← mkLambdaFVars binders eqProof)
    discard <| addVeilTheorem (toCoreSimplifiedEqName nm) eqStatement eqProof

private def Module.simplifyLocalRPropCoreBySynthesis (mod : Module) (nm : Name) : TermElabM Unit := do
  if !mod._useLocalRPropTC then return
  let some dk := mod._declarations[nm]?
    | throwError "simplifyLocalRPropCore: {nm} not found in module declarations"
  let (nmParams, _) ← mod.declarationAllParams nm dk
  -- `nm` may take more parameters than `LocalRProp` (e.g. `Invariants`
  -- takes extra params beyond the module parameters)
  let nmBinders ← nmParams.mapM (·.binder)
  elabBinders nmBinders fun vs => do
    let localRPropArgs ← mod.parameters.mapM (·.arg)
    -- Step 1: construct and synthesize the LocalRProp instance
    let nmApp ← do
      let nmFull ← resolveGlobalConstNoOverloadCore nm
      mkAppOptM nmFull (vs.map some)
    let instType ← do
      -- NOTE: Ideally, we could also construct it only at the `Expr` level,
      -- but that requires filtering out the parameters that are not needed,
      -- which is a bit tricky.
      let tm ← `(@$localRPropTC $localRPropArgs* Prop)
      let tc ← withoutErrToSorry <| elabTermAndSynthesize tm none
      pure <| mkApp tc nmApp
    let inst ← synthInstance instType
    let core ← mkProjection inst `core
    let simplified ← normalizeLocalRPropCore core
    let coreName ← saveNormalizedLocalRPropCore nm vs simplified
    let coreEq ← mkProjection inst `core_eq
    let ty ← inferType coreEq >>= instantiateMVars
    forallTelescope ty fun args eq => do
      let some (_, _, rhs) := eq.eq? | throwError "unexpected shape of core_eq type for {nm}"
      let lhs := mkAppN nmApp args
      saveNormalizedLocalRPropEq nm coreName vs args lhs rhs core (mkAppN coreEq args) simplified

/-- Preserve instance selection if user-supplied instances can participate.
Inspect the active class index without synthesizing any of the conjunctions. -/
private def hasOnlyGeneratedLocalRPropInstances (className : Name) : MetaM Bool := do
  if (← getLocalInstances).any (·.className == className) then return false
  let env ← getEnv
  let mut hasConjunction := false
  let entries : List (Name × InstanceEntry) := (instanceExtension.getState env).instanceNames.toList
  for (name, entry) in entries do
    match (entry.keys[0]? : Option DiscrTree.Key) with
    | some (.const n _) =>
      if n == className then
        unless generatedLocalRProp.hasTag env name do return false
        hasConjunction := hasConjunction || conjunctionLocalRProp.hasTag env name
    | some .star => return false -- A wildcard entry could also match this class.
    | _ => pure ()
  return hasConjunction

/-- Read exactly the outer conjunction emitted by `assembleInvariants`.
A clause whose own definition is a conjunction is still a single leaf. -/
private def getInvariantConjuncts (body : Expr) (count : Nat) : MetaM (Array Expr) := do
  let mut rest := body
  let mut conjuncts := #[]
  for _ in [:count - 1] do
    unless rest.isAppOfArity ``And 2 do throwError "unexpected assembled invariant conjunction"
    conjuncts := conjuncts.push rest.appFn!.appArg!
    rest := rest.appArg!
  return conjuncts.push rest

/-- Reuse the clause's elaborated arguments, including its own extracted
Decidable instances, in the order expected by its generated certificate. -/
private def getInvariantLocalRProp (clause : Expr) (theoryStateArgs : Array Expr) : MetaM Expr := do
  let some clauseName := clause.getAppFn.constName?
    | throwError "expected a named invariant clause"
  let clauseArgs := clause.getAppArgs
  let params := clauseArgs.extract 0 (clauseArgs.size - 2)
  unless clauseArgs.size ≥ 2 && clauseArgs.extract params.size clauseArgs.size == theoryStateArgs do
    throwError "unexpected theory and state arguments for {clauseName}"
  let name := clauseName ++ `instLocalRProp
  let env ← getEnv
  unless generatedLocalRProp.hasTag env name && isInstanceCore env name do
    throwError "no active generated locality instance for {clauseName}"
  let info ← getConstInfo name
  -- These certificates bind the same prefix as their predicate. Leave
  -- other binder or universe layouts to normal instance synthesis.
  unless info.levelParams.isEmpty && info.type.getForallArity == params.size do
    throwError "unexpected locality parameters for {clauseName}"
  return mkAppN (mkConst name) params

/-- Abstract the theory and state fields once so every clause in the
conjunction refers to the same field binders. -/
private def mkInvariantConjunctionCore (coreProjections : Array Expr) (fieldCount : Nat) : MetaM Expr := do
  let cores ← coreProjections.mapM fun projection => withReducibleAndInstances <| whnf projection
  lambdaBoundedTelescope cores[0]! fieldCount fun fields _ => do
    let bodies := cores.map (·.beta fields)
    mkLambdaFVars fields (bodies.pop.foldr mkAnd bodies.back!)

/-- Combine the clause equalities in assembly order. The first clause's RHS
also supplies the field application template for the named simplified core. -/
private def mkInvariantConjunctionEq (coreEqs : Array Expr) (theoryStateArgs : Array Expr) :
    MetaM (Expr × Expr) := do
  let leaves ← coreEqs.mapM fun coreEq => do
    let proof := mkAppN coreEq theoryStateArgs
    let some (_, lhs, rhs) := (← inferType proof).eq?
      | throwError "expected an equality from the generated locality instance"
    return (lhs, rhs, proof)
  -- Supply all endpoints to `congrArg₂ And` so Lean need not infer the type
  -- of the growing conjunction proof at each step of the right fold.
  let prop := mkSort .zero
  let u := Level.succ .zero
  let andCongr := mkAppN (mkConst ``congrArg₂ [u, u, u]) #[prop, prop, prop, mkConst ``And]
  let (_, _, proof) := leaves.pop.foldr (init := leaves.back!) fun (p, p', hp) (q, q', hq) =>
    (mkAnd p q, mkAnd p' q', mkAppN andCongr #[p, p', q, q', hp, hq])
  let (_, templateRhs, _) := leaves[0]!
  return (templateRhs, proof)

private def Module.simplifyAssembledInvariantCore (mod : Module) (nm : Name) : TermElabM Unit := do
  let className ← resolveGlobalConstNoOverloadCore localRPropTCName
  unless ← hasOnlyGeneratedLocalRPropInstances className do
    throwError "the active locality instances are not Veil's defaults"
  let nmFull ← resolveGlobalConstNoOverloadCore nm
  let definition ← getConstInfoDefn nmFull
  lambdaTelescope definition.value fun xs body => do
    unless xs.size ≥ 2 do throwError "expected theory and state binders for {nm}"
    let params := xs.extract 0 (xs.size - 2)
    let theoryStateArgs := xs.extract params.size xs.size
    let clauses ← getInvariantConjuncts body mod.invariants.size
    let instances ← clauses.mapM (getInvariantLocalRProp · theoryStateArgs)
    let coreProjections ← instances.mapM (mkProjection · `core)
    let fieldCount := mod.immutableComponents.size + mod.mutableComponents.size
    let core ← mkInvariantConjunctionCore coreProjections fieldCount
    let simplified ← normalizeLocalRPropCore core
    let coreName ← saveNormalizedLocalRPropCore nm params simplified

    let coreEqs ← instances.mapM (mkProjection · `core_eq)
    -- Take the proof binders from `core_eq` to preserve the exported theorem's
    -- argument names, even though `Invariants` calls its theory binder `rd`.
    forallTelescope (← inferType coreEqs[0]! >>= instantiateMVars) fun eqArgs _ => do
      let (templateRhs, proof) ← mkInvariantConjunctionEq coreEqs eqArgs
      let lhs := mkAppN (mkConst nmFull) (params ++ eqArgs)
      saveNormalizedLocalRPropEq nm coreName params eqArgs lhs templateRhs coreProjections[0]! proof simplified

/-- Simplify the assembled invariant core directly when the generated
certificates are active. Retain instance synthesis for other cases. -/
def Module.simplifyLocalRPropCore (mod : Module) (nm : Name) : TermElabM Unit :=
  withTraceNode `veil.perf.elaborator.decl.Invariants.locality (fun _ => return m!"locality for {nm}") do
    if !mod._useLocalRPropTC then return
    if nm == assembledInvariantsName && mod.invariants.size > 1 then
      let saved ← Term.saveState
      try
        -- Finish checking the generated artifacts before committing to this
        -- path, so a kernel error can still restore the state and fall back.
        withOptions (Elab.async.set · false) <| mod.simplifyAssembledInvariantCore nm
        trace[veil.localRProp.assembly] "assembled locality from generated certificates"
        return
      catch ex =>
        if ex.isInterrupt then throw ex
        saved.restore
        trace[veil.localRProp.assembly] "using instance synthesis: {ex.toMessageData}"
    mod.simplifyLocalRPropCoreBySynthesis nm

/-! ## Assembled Definition Simplification -/

/-- Simplify an assembled definition (e.g. `Invariants`) by applying
`replaceLocalRPropGeneralCase` to rewrite each sub-predicate into its
`LocalRProp.core` form, then register the result as a `core_eq` theorem. -/
def Module.simplifyAssembledWithLocalRProp (mod : Module) (nm : Name) : TermElabM Unit := do
  if !mod._useLocalRPropTC then return
  try
    let nmFull ← resolveGlobalConstNoOverloadCore nm
    let info ← getConstInfoDefn nmFull
    lambdaTelescope info.value fun xs body => do
      let simp : Simp.Simplifier := Simp.unfold #[nmFull]
        |>.andThen (Simp.simp #[``replaceLocalRPropGeneralCase])
      let simpResult ← simp body
      let lhs ← mkAppOptM nmFull (xs.map Option.some)
      let eqStatement ← mkEq lhs simpResult.expr
      let eqStatement ← instantiateMVars $ ← mkForallFVars xs eqStatement
      let eqProof ← instantiateMVars $ ← mkLambdaFVars xs (← simpResult.getProof)
      let _ ← addVeilTheorem (nm ++ `core_eq) eqStatement eqProof
  catch ex =>
    logWarning m!"unable to simplify {nm} with LocalRProp: {ex.toMessageData}"

end Veil
