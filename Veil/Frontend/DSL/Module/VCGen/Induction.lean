module

public meta import Lean
public meta import Veil.Frontend.DSL.Module.Representation
public meta import Veil.Frontend.DSL.Module.Util
public meta import Veil.Frontend.DSL.Infra.EnvExtensions
public meta import Veil.Frontend.DSL.Infra.Metadata
public meta import Veil.Util.Meta
public meta import Veil.Core.Tools.Verifier.Server
public meta import Veil.Frontend.DSL.Tactic
-- FIXME: it really doesn't make sense to import this here
public meta import Veil.Core.UI.Verifier.Model
public meta import Veil.Core.UI.Verifier.InductionCounterexample
public meta import Veil.Frontend.DSL.Module.VCGen.Common
public meta import Veil.Backend.Tactic.Frame

public meta section

/-!
# Induction VC Generation

This module provides VC generation for inductive invariant verification.
It handles the standard invariant preservation VCs for actions and initializers.
-/

open Lean Elab Term Command

namespace Veil

/-! ## Induction-Specific Result Processing -/

/-- Process SMT outputs and build counterexamples for inductive VCs. -/
private def overallSmtResult [Monad m] [MonadEnv m] [MonadError m] [MonadLiftT BaseIO m]
    [MonadLiftT MetaM m] (actName : Name) (outputs : Array SmtOutput) : m (Option SmtResult) := do
  let mod ← getCurrentModule
  buildSmtResult outputs (fun sat => do
    sat.filterMapM (fun ce => return ← ce.mapM (fun ce => do
      try
        let veilModel ← buildCounterexampleExprs ce mod actName
        let structuredJson : Json ← unsafe veilModel.toJson
        return .some { raw := ce, rawHtml := ← renderSmtModel ce, structuredJson := structuredJson }
      catch ex =>
        dbg_trace "Failed to build counterexample; exception: {← ex.toMessageData.toString}"
        return none)))

/-- Create a DischargerResult from SMT outputs for inductive VCs. -/
private def mkDischargerResult [Monad m] [MonadEnv m] [MonadError m] [MonadLiftT BaseIO m]
    [MonadLiftT (EIO Std.CloseableChannel.Error) m] [MonadLiftT MetaM m]
    (expectedName : Name) (actName : Name)
    (ch : Std.CloseableChannel ((Name × Nat) × Smt.AsyncOutput))
    (data : Witness ⊕ Exception) (time : Nat) : m (DischargerResult SmtResult) := do
  let outputs ← collectSmtOutputs ch expectedName
  let result ← overallSmtResult actName outputs
  match result with
  | .some result => match result with
    | .error exs => return .error exs time
    | .sat _ => return .disproven result time
    | .unknown _ => return .unknown result time
    | .unsat _ => do
      match data with
      | .inl witness => return .proven (some witness) result time
      | _ =>
        let s := "mkDischargerResult: overallSmtResult is unsat, but no witness provided"
        dbg_trace s; throwError s
  | .none =>
    match data with
    | .inl witness => return .proven (some witness) .none time
    | .inr ex =>
      match ← unknownReasonFromException? ex with
      | some reason => return .unknown (.some (.unknown #[reason])) time
      | none => return .error #[(ex, s!"{← ex.toMessageData.toString}")] time

/-! ## VC Discharger -/

/-- Create a discharger for inductive verification conditions. -/
def VCDischarger.fromTerm (term : Term) (actName : Name) (vcStatement : VCStatement)
    (dischargerId : DischargerIdentifier)
    (nameSuffix : String := "")
    (ch : Std.Channel (ManagerNotification VCMetadata SmtResult))
    (_cancelTk? : Option IO.CancelToken := none)
    (proof? : Option (TermElabM Witness) := none) : CommandElabM (Discharger SmtResult) := do
  let dischargerId :=
    if nameSuffix.isEmpty then dischargerId
    else { dischargerId with name := Name.mkSimple s!"{dischargerId.name.getString!}{nameSuffix}" }
  -- Proof inlining only needs declarations, not mutable runtime handles.
  let env0 := Veil.Verifier.clearVerifierRuntime (← getEnv)
  Discharger.fromTermWith term vcStatement dischargerId ch (proof? := proof?) fun smtCh data time => do
    let data : Witness ⊕ Exception ← match data with
      | .inl witness => do
        let witness ← inlineFreshProofs env0 witness
        -- A throw here is caught by `Discharger.fromTermWith`, which re-invokes
        -- us with the exception (`.inr`); `mkDischargerResult` then throws its
        -- "unsat, but no witness provided" when the solver succeeded but the
        -- tactic still failed, and the fallback error result is published.
        if witness.hasMVar || witness.hasFVar || witness.hasSyntheticSorry then
          throwError "unsolved goals"
        pure (.inl witness)
      | .inr ex => pure (.inr ex)
    mkDischargerResult dischargerId.name actName smtCh data time

/-! ## VC Statement Building -/

private def DeclarationKind.assumesInvariantsForInductionVC : DeclarationKind → Bool
  | .procedure .initializer => false
  | _ => true

private def mkInductionPrecondition [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    (mod : Module) (dependsOn : Std.HashSet Name) (assumesInvariants : Bool) : m Term := do
  if assumesInvariants then
    let (_, invArgs) ← mod.declarationAllBindersArgs assembledInvariantsName
      (.derivedDefinition .invariantLike dependsOn)
    `(term| (@$assembledInvariants $invArgs*))
  else
    `(term| (fun _ _ => $(mkIdent ``True)))

private def mkVCForSpecTheorem [Monad m] [MonadMacroAdapter m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadEnv m]
    [MonadRecDepth m] [MonadResolveName m] [MonadTrace m] [MonadOptions m]
    [AddMessageContext m] [MonadLiftT IO m]
    (mod : Module) (actName : Name) (propertyName : Name) (actKind : DeclarationKind)
    (specName : Name) (vcName : Name) (vcKind : InductionVCKind)
    (style : VCStyle := .wp) (extraDeps : Std.HashSet Name := {})
    (extraBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[])
    (extraTerms : Array Term := #[]) : m (VCData VCMetadata) := do
  -- FIXME: make all the name-related/parameter functions work with `ext` names
  let assumesInvariants := actKind.assumesInvariantsForInductionVC
  let baseDeps :=
    if assumesInvariants then
      #[actName, assembledAssumptionsName, assembledInvariantsName]
    else
      #[actName, assembledAssumptionsName]
  let dependsOn := extraDeps.insertMany baseDeps
  let (thmBaseParams, thmExtraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·)
    (.derivedDefinition .theoremLike dependsOn)
  -- NOTE: the VCs are stated in terms of `act.ext` (for WP) or `act.ext.tr` (for TR)
  let actionIdent := match style with
    | .wp => toExtName actName
    | .tr => toTransitionName (toExtName actName)
  let ((_, allModArgs), (actBinders, actArgs)) ← mod.declarationSplitBindersArgs actName actKind
  let (_, assArgs) ← mod.declarationAllBindersArgs assembledAssumptionsName
    (.derivedDefinition .assumptionLike dependsOn)
  let preTerm ← mkInductionPrecondition mod dependsOn assumesInvariants
  return {
    name := vcName,
    params := ← (thmBaseParams ++ thmExtraParams).mapM (·.binder),
    statement := ← expandTermMacro $ ← `(term|
      forall? $actBinders* $extraBinders*,
        $(mkIdent specName)
          (@$(mkIdent actionIdent) $allModArgs* $actArgs*)
          (@$assembledAssumptions $assArgs*)
          $preTerm
          $extraTerms:term*
    ),
    metadata := .induction {
      kind := vcKind,
      style := style,
      «action» := actName,
      property := propertyName,
      baseParams := thmBaseParams,
      extraParams := thmExtraParams,
      stmtDerivedFrom := dependsOn
    }
  }

private def mkDoesNotThrowVC [Monad m] [MonadMacroAdapter m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadEnv m]
    [MonadRecDepth m] [MonadResolveName m] [MonadTrace m] [MonadOptions m]
    [AddMessageContext m] [MonadLiftT IO m]
    (mod : Module) (actName : Name) (actKind : DeclarationKind) (vcKind : InductionVCKind)
    : m (VCData VCMetadata) := do
  mkVCForSpecTheorem mod actName actKind (propertyName := `doesNotThrow)
    ``VeilM.doesNotThrowAssuming_ex (Name.mkSimple s!"{actName}_doesNotThrow") vcKind
    (extraBinders := #[← `(bracketedBinder| ($exception:ident : Int))])
    (extraTerms := #[← `(term| $exception:ident)])

private def mkMeetsSpecificationIfSuccessfulClauseVC [Monad m] [MonadMacroAdapter m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadEnv m] [MonadRecDepth m] [MonadResolveName m]
    [MonadTrace m] [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m]
    (mod : Module) (actName : Name) (actKind : DeclarationKind) (invariantClause : Name)
    (vcKind : InductionVCKind) : m (VCData VCMetadata) := do
  let extraDeps : Std.HashSet Name := {invariantClause}
  let extraTerms := #[← `(term|
    (@$(mkIdent invariantClause)
      $(← mod.declarationAllArgs invariantClause (.stateAssertion .invariant))*) )]
  mkVCForSpecTheorem mod actName (propertyName := invariantClause) actKind
    ``VeilM.meetsSpecificationIfSuccessfulAssuming
    (Name.mkSimple s!"{actName}_{invariantClause}") vcKind
    (extraDeps := extraDeps)
    (extraTerms := extraTerms)

private def mkPreservesInvariantsIfSuccessfulVC [Monad m] [MonadMacroAdapter m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    [MonadEnv m] [MonadRecDepth m] [MonadResolveName m] [MonadTrace m]
    [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m]
    (mod : Module) (actName : Name) (actKind : DeclarationKind) (vcKind : InductionVCKind)
    : m (VCData VCMetadata) := do
  mkVCForSpecTheorem mod actName actKind (propertyName := `preservesInvariants)
    ``VeilM.preservesInvariantsIfSuccessfulAssuming
    (Name.mkSimple s!"{actName}_preservesInvariants") vcKind

private def mkSucceedsAndInvariantsIfSuccessfulVC [Monad m] [MonadMacroAdapter m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
    [MonadEnv m] [MonadRecDepth m] [MonadResolveName m] [MonadTrace m]
    [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m]
    (mod : Module) (actName : Name) (actKind : DeclarationKind) (vcKind : InductionVCKind)
    : m (VCData VCMetadata) := do
  mkVCForSpecTheorem mod actName actKind (propertyName := `succeedsAndPreservesInvariants)
    ``VeilM.succeedsAndPreservesInvariantsAssuming
    (Name.mkSimple s!"{actName}_succeedsAndPreservesInvariants") vcKind

/-- Generate a TR-style (transition-based) VC for checking if an action preserves
an invariant clause. For ordinary actions this is the fallback VC; for actions
defined with `transition`, this is the primary VC. -/
private def mkMeetsSpecificationIfSuccessfulClauseTrVC [Monad m] [MonadMacroAdapter m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadEnv m] [MonadRecDepth m] [MonadResolveName m]
    [MonadTrace m] [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m]
    (mod : Module) (actName : Name) (actKind : DeclarationKind) (invariantClause : Name)
    (vcKind : InductionVCKind) : m (VCData VCMetadata) := do
  let extraDeps : Std.HashSet Name := {invariantClause}
  let extraTerms := #[← `(term|
    (@$(mkIdent invariantClause)
      $(← mod.declarationAllArgs invariantClause (.stateAssertion .invariant))*) )]
  mkVCForSpecTheorem mod actName (propertyName := invariantClause) actKind
    ``Transition.meetsSpecificationIfSuccessfulAssuming
    (Name.mkSimple s!"{actName}_{invariantClause}_tr") vcKind
    (style := .tr) (extraDeps := extraDeps)
    (extraTerms := extraTerms)

/-! ## Module VC Generation -/

/-- Get the list of actions/initializers that need VC generation. -/
private def Module.actsToCheck (mod : Module) : Array ProcedureSpecification :=
  mod.procedures.filter (fun s => match s.info with
    | .action _ _ | .initializer => true
    | .procedure _ => false)

-- NOTE: This function could be the private helper of `elabProveVeilInvariantGoal`,
-- but it's here to use the `private` definitions in this module.
/-- Rebuild an interactive goal from the specification in the current environment,
using the same builders as automatic verification, rather than the mutable manager. -/
def Module.mkInvariantGoalVC (mod : Module) (actionId propertyId : Ident)
    (style : VCStyle) : CommandElabM (VCData VCMetadata) := do
  let some act := mod.actsToCheck.find? (·.name == actionId.getId)
    | throwErrorAt actionId "unknown action or initializer `{actionId.getId}`"
  if propertyId.getId == `doesNotThrow then
    unless style == .wp do
      throwErrorAt propertyId "`doesNotThrow` only supports `using wp`"
    return ← mkDoesNotThrowVC mod act.name act.declarationKind .primary
  unless mod.checkableInvariants.any (·.name == propertyId.getId) do
    throwErrorAt propertyId "unknown invariant `{propertyId.getId}`"
  match style with
  | .wp => mkMeetsSpecificationIfSuccessfulClauseVC mod act.name act.declarationKind propertyId.getId .primary
  | .tr => mkMeetsSpecificationIfSuccessfulClauseTrVC mod act.name act.declarationKind propertyId.getId .primary

/-- Generate doesNotThrow VCs for all actions.
    These VCs check that actions don't throw exceptions assuming the invariants hold. -/
def Module.generateDoesNotThrowVCs (mod : Module) : CommandElabM Unit := do
  let actsToCheck := mod.actsToCheck
  let wpTactic ← `(by veil_solve_wp_doesnotthrow)
  -- Prepare VC data outside the lock
  let vcData ← actsToCheck.mapM fun act =>
    return (act, ← mkDoesNotThrowVC mod act.name act.declarationKind InductionVCKind.primary)
  -- Add all VCs atomically
  Verifier.withVCManager fun ref => do
    for (act, vc) in vcData do
      let mgr ← ref.get
      let (mgr, vcId) := mgr.addVC vc {} #[]
      let mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm wpTactic act.name (nameSuffix := "_WP"))
      ref.set mgr

section ActionPrefix
open Meta

/-! ## Action prefix

The WP VCs of one action differ only in the clause after the action: the bridge theorem,
the unfolding of the action's local WP, and the simplification of the hypotheses are the same
for every clause. The prefix does that work once per action, with the postcondition left
opaque, and closes the remaining goal into a statement. Each clause then instantiates that
statement with its own clause, proves it, and applies the shared lemma.
-/

/-- The shared part of an action's WP invariant VCs. Both terms are closed. -/
private structure ActionPrefix where
  /-- `fun xs P [inst] (h : residual xs P inst) => proof of the VC for postcondition P`. -/
  shared : Expr
  /-- `fun xs P [inst] => residual statement`, where `xs` are the VC's binders. -/
  residual : Expr
  /-- How many leading binders of the residual statement the prefix introduced. -/
  numLocals : Nat

/-- One action's shared work: its prefix, and the outcome of the grind session for each of its
WP clauses. The first clause to need the prefix computes it and runs the session. -/
private structure ActionPrefixSlot where
  /-- The prefix, once computed, and whether a grind session has been started. -/
  state : Std.Mutex (Option (Except String ActionPrefix) × Bool)
  /-- The action's WP clause VCs, each with the closed proof `grind` found, if any. -/
  clauses : Array (Name × VCData VCMetadata × IO.Promise (Option Expr))

private def runTacticOn (g : MVarId) (tac : TSyntax `tactic) : TermElabM (List MVarId) :=
  Term.withoutErrToSorry <| Tactic.run g (Tactic.evalTactic tac)

/-- Parse tactic text in the current environment. Parsed rather than quoted, so that simp set
names resolve without hygiene and `+instances` needs no antiquotation. -/
private def parseTactic (src : String) : TermElabM (TSyntax `tactic) := do
  match Parser.runParserCategory (← getEnv) `tactic src with
  | .ok stx => return ⟨stx⟩
  | .error e => throwError "action prefix: cannot parse tactic: {e}"

private def prefixSimpTactic : TermElabM (TSyntax `tactic) :=
  parseTactic "((open Classical in veil_simp +instances only [smtSimp]); veil_intro_ho)"

/-- The per-clause part of `veil_solve_wp`, after the clause is substituted into the residual. -/
private def clauseTailTactic : TermElabM (TSyntax `tactic) :=
  parseTactic "((unhygienic intros); veil_dsimp +instances only [nextSimp]; \
    __veil_neutralize_decidable_inst; (open Classical in veil_simp +instances only [smtSimp]); \
    veil_intro_ho; veil_fol !)"

/-- The postcondition clause of a WP VC body and its `LocalRProp` instance. -/
private def clauseAndInstance (body : Expr) : MetaM (Expr × Expr) := do
  let post := body.getAppArgs.back!
  let some clause := post.getAppFn.constName?
    | throwError "action prefix: the postcondition is not an assertion{indentExpr post}"
  let instName := clause ++ `instLocalRProp
  unless (← getEnv).contains instName do
    throwError "action prefix: no LocalRProp instance {instName}"
  return (post, mkAppN (mkConst instName) post.getAppArgs)

/-- Compute the prefix from one of the action's WP VC statements. -/
private def computeActionPrefix (env0 : Environment) (ty : Expr) : TermElabM ActionPrefix := do
  forallTelescope ty fun xs body => do
    let (post0, inst0) ← clauseAndInstance body
    let postTy ← inferType post0
    let instTy0 ← inferType inst0
    withLocalDeclD `P postTy fun P => do
    let instTy := instTy0.replace fun e => if e == post0 then some P else none
    withLocalDecl `instP .instImplicit instTy fun instP => do
      let bodyP := mkAppN body.getAppFn (body.getAppArgs.set! (body.getAppNumArgs - 1) P)
      let g ← mkFreshExprSyntheticOpaqueMVar bodyP
      let gs ← runTacticOn g.mvarId! (← `(tactic| veil_apply_local_wp))
      let rs ← gs.flatMapM fun g => do runTacticOn g (← prefixSimpTactic)
      let [r] := rs | throwError "action prefix: expected one residual goal, got {rs.length}"
      let instIdx := (← instP.fvarId!.getDecl).index
      let (locals, residual) ← r.withContext do
        let locals := (← getLCtx).foldl (init := #[]) fun acc d =>
          if d.index > instIdx && !d.isImplementationDetail then acc.push d.toExpr else acc
        return (locals, ← mkForallFVars locals (← instantiateMVars (← r.getType)))
      withLocalDeclD `hres residual fun hres => do
        r.assign (mkAppN hres locals)
        let shared ← instantiateMVars g
        let shared ← mkLambdaFVars (xs ++ #[P, instP, hres]) shared
        let shared ← inlineFreshProofs env0 shared (rec := true)
        let residual ← mkLambdaFVars (xs ++ #[P, instP]) residual
        if shared.hasMVar || shared.hasFVar || residual.hasMVar || residual.hasFVar then
          throwError "action prefix: the shared lemma is not closed"
        return { shared, residual, numLocals := locals.size }

/-- The prefix, computed on first use. Also claims the grind session when `claimSession` is set
and no one has started it; the second component says whether this caller owns it. -/
private def getActionPrefix (slot : ActionPrefixSlot) (env0 : Environment) (ty : Expr)
    (claimSession : Bool) : TermElabM (Except String ActionPrefix × Bool) :=
  slot.state.atomically do
    let (pre?, started) ← get
    let pre ← match pre? with
      | some pre => pure pre
      | none => try pure (.ok (← computeActionPrefix env0 ty))
          catch ex => pure (.error (← ex.toMessageData.toString))
    let owner := claimSession && !started && pre matches .ok _
    set (some pre, started || owner)
    return (pre, owner)

/-- The clause's residual goals after the action prefix and the per-clause tail, ready for the
solver, together with the VC's proof in terms of them. `none` when the tail fails. -/
private def prefixResidualGoals (pre : ActionPrefix) (ty : Expr) :
    TermElabM (Option (List MVarId × Expr)) := do
  try
    forallTelescope ty fun xs body => do
      let (post, inst) ← clauseAndInstance body
      let goal ← mkFreshExprSyntheticOpaqueMVar (pre.residual.beta (xs ++ #[post, inst]))
      let rest ← runTacticOn goal.mvarId! (← clauseTailTactic)
      let proof ← mkLambdaFVars xs (pre.shared.beta (xs ++ #[post, inst, goal]))
      return some (rest, proof)
  catch _ => return none

/-- `grind` limits for the shared session: lower than the defaults, so failing clauses give up
sooner. On NOPaxos this keeps every clause the defaults prove. -/
private def sessionGrindConfig : Grind.Config := { splits := 2, ematch := 2 }

/-- Load the action's shared hypotheses into `grind` once and try every WP clause from that
state. Resolves each clause's promise with its closed proof, or `none`, always. -/
private def runGrindSession (slot : ActionPrefixSlot) (env0 : Environment) (pre : ActionPrefix)
    (ty : Expr) : TermElabM Unit := do
  try
    forallTelescope ty fun xs body0 => do
      let (post0, inst0) ← clauseAndInstance body0
      let postTy ← inferType post0
      let instTy0 ← inferType inst0
      withLocalDeclD `P postTy fun P => do
      let instTy := instTy0.replace fun e => if e == post0 then some P else none
      withLocalDecl `instP .instImplicit instTy fun instP => do
        -- Introduce the shared hypotheses once: they form the context of every clause goal.
        let m ← mkFreshExprSyntheticOpaqueMVar (pre.residual.beta (xs ++ #[P, instP]))
        let (locals, base) ← m.mvarId!.introNP pre.numLocals
        let target ← base.withContext do instantiateMVars (← base.getType)
        let mut goals := #[]
        for (_, vc, promise) in slot.clauses do
          let body ← instantiateForall (← vc.toVCStatement.type) xs
          let (post, inst) ← clauseAndInstance body
          let g ← base.withContext <|
            mkFreshExprSyntheticOpaqueMVar (target.replaceFVars #[P, instP] #[post, inst])
          let [g'] ← runTacticOn g.mvarId! (← parseTactic "veil_dsimp +instances only [nextSimp]")
            | continue
          goals := goals.push (post, inst, promise, g, g')
        let params ← Grind.mkDefaultParams sessionGrindConfig
        let budget := 1000 * veil.actionPrefix.grindHeartbeats.get (← getOptions)
        let proven ← Grind.GrindM.run (params := params) do
          let shared ← (← Grind.mkGoal base).internalizeAll
          goals.mapM fun (_, _, _, _, g') => do
            let g' ← Sym.preprocessMVar g'
            -- A clause `grind` does not prove within the budget is left to the solver.
            try
              Core.withCurrHeartbeats <|
                withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget }) do
                  match ← ({ shared with mvarId := g' } : Grind.Goal).grind with
                  | .closed => pure true
                  | .failed _ => pure false
            catch _ => pure false
        for ((post, inst, promise, g, _), ok) in goals.zip proven do
          let proof? ← if !ok then pure none else try
              let pf ← instantiateMVars (Expr.mvar g.mvarId!)
              let residualProof ← base.withContext <| mkLambdaFVars (locals.map mkFVar) pf
              let proof ← mkLambdaFVars xs (pre.shared.beta (xs ++ #[post, inst, residualProof]))
              let proof ← inlineFreshProofs env0 proof (rec := true)
              pure (if proof.hasMVar || proof.hasFVar then none else some proof)
            catch _ => pure none
          promise.resolve proof?
  finally
    -- Every waiting clause must be released, whatever happened above.
    for (_, _, promise) in slot.clauses do
      unless ← promise.isResolved do promise.resolve none

/-- `veil_solve_wp`, using the action's shared prefix when it applies. With `grind+smt`
(`useGrind`), `grind` first tries all of the action's clauses in one session that loads the
shared hypotheses once, and clauses it does not prove go to SMT alone. Otherwise the configured
solver runs once on the prefix path's residual goals, or inside `veil_solve_wp` when the prefix
does not apply. Solver failures are reported as they are, so a counterexample or timeout is
never retried. -/
private def solveWpWithPrefix (slot : ActionPrefixSlot) (env0 : Environment) (useGrind : Bool)
    (vc : VCData VCMetadata) : TermElabM Witness := do
  let ty ← vc.toVCStatement.type
  let (pre, owner) ← getActionPrefix slot env0 ty (claimSession := useGrind)
  if let .ok pre := pre then
    if owner then runGrindSession slot env0 pre ty
    if useGrind then
      if let some (_, _, promise) := slot.clauses.find? (·.1 == vc.name) then
        if let some (some proof) ← IO.wait promise.result? then
          return proof
    if let some (goals, proof) ← prefixResidualGoals pre ty then
      -- After the grind session, the clause goes to SMT alone rather than to grind again.
      let solve ← if useGrind then `(tactic| veil_smt) else `(tactic| veil_solve)
      for g in goals do
        let rest ← runTacticOn g solve
        unless rest.isEmpty do throwError "veil_solve left goals unsolved"
      return ← instantiateMVars proof
  instantiateMVars <| ← withSynthesize (postpone := .no) <| withoutErrToSorry <|
    elabTermEnsuringType (← `(by veil_solve_wp)) ty

end ActionPrefix

/-- WP clauses try framing first, then the WP solver, which uses the action's shared prefix
when `veil.actionPrefix` is set. TR clauses go directly to the TR solver. -/
private def addInvariantDischargers (mgr : VCManager VCMetadata SmtResult) (id : VCId)
    (vc : VCData VCMetadata) (frame : FrameDischarger) (slot : ActionPrefixSlot) :
    CommandElabM (VCManager VCMetadata SmtResult) := do
  let .induction info := vc.metadata | throwError "expected an induction VC"
  match info.style with
  | .wp =>
    let mgr ← if veil.frame.get (← getOptions) then
      mgr.addProofDischarger id (← `(by veil_frame)) "FRAME" (some (frame.proveInvariant vc))
    else pure mgr
    let proof? ← if veil.actionPrefix.get (← getOptions) then
      let env0 ← Verifier.clearVerifierRuntime <$> getEnv
      let useGrind := veil.solver.get (← getOptions) matches .grindAndSMT
      pure (some (solveWpWithPrefix slot env0 useGrind vc))
    else pure none
    mgr.mkAddDischarger id (VCDischarger.fromTerm (← `(by veil_solve_wp)) info.action
      (nameSuffix := "_WP") (proof? := proof?))
  | .tr =>
    mgr.mkAddDischarger id (VCDischarger.fromTerm (← `(by veil_solve_tr)) info.action (nameSuffix := "_TR"))

/-- Generate invariant preservation VCs for all actions × invariant clauses.
    These VCs check that each action preserves each invariant clause. -/
def Module.generateInvariantVCs (mod : Module) : CommandElabM Unit := do
  let actsToCheck := mod.actsToCheck
  -- Build the statements outside the manager lock.
  let vcData ← actsToCheck.foldlM (init := (#[] : Array (Array _))) fun acc act => do
    let frame ← FrameDischarger.forAction act.info
    let trPrimary := act.info.isTransition
    let mut pairs := #[]
    for invClause in mod.checkableInvariants do
      let wpVC ← mkMeetsSpecificationIfSuccessfulClauseVC mod act.name
        act.declarationKind invClause.name
        (if trPrimary then InductionVCKind.alternative else InductionVCKind.primary)
      let trVC ← mkMeetsSpecificationIfSuccessfulClauseTrVC mod act.name
        act.declarationKind invClause.name
        (if trPrimary then InductionVCKind.primary else InductionVCKind.alternative)
      -- Relational actions try TR first; ordinary actions and initializers try WP first.
      pairs := pairs.push (if trPrimary then (trVC, wpVC) else (wpVC, trVC), wpVC)
    -- The action's WP clauses share one slot: its prefix and its grind session.
    let clauses ← pairs.mapM fun (_, wpVC) => do return (wpVC.name, wpVC, ← IO.Promise.new)
    let slot : ActionPrefixSlot := { state := ← Std.Mutex.new (none, false), clauses }
    return acc.push (pairs.map fun ((primary, alternative), _) => (primary, alternative, frame, slot))
  -- Create the VCs action by action. Interleaving actions clause by clause was slower on
  -- Ivy/ReliableBroadcast (12.9 s vs 9.3 s with 14 workers) and no faster elsewhere.
  let vcData := vcData.flatMap id
  Verifier.withVCManager fun ref => do
    for (primary, alternative, frame, slot) in vcData do
      let (mgr, id) := (← ref.get).addVC primary {} #[]
      let mgr ← addInvariantDischargers mgr id primary frame slot
      let (mgr, altId) := mgr.addAlternativeVC alternative id #[]
      ref.set (← addInvariantDischargers mgr altId alternative frame slot)

/-- Generate all VCs (both doesNotThrow and invariant preservation). -/
def Module.generateVCs (mod : Module) : CommandElabM Unit := do
  mod.generateDoesNotThrowVCs
  mod.generateInvariantVCs

end Veil
