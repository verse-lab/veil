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
public meta import Veil.Frontend.DSL.Module.ProofInstantiation
public meta import Veil.Frontend.DSL.Module.VCGen.Frame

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
    (_cancelTk? : Option IO.CancelToken := none) : CommandElabM (Discharger SmtResult) := do
  let dischargerId :=
    if nameSuffix.isEmpty then dischargerId
    else { dischargerId with name := Name.mkSimple s!"{dischargerId.name.getString!}{nameSuffix}" }
  -- Proof inlining only needs declarations, not mutable runtime handles.
  let env0 := Veil.Verifier.clearVerifierRuntime (← getEnv)
  Discharger.fromTermWith term vcStatement dischargerId ch fun smtCh data time => do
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
    (extraBinders := #[← `(bracketedBinder| ($exception:ident : ExId))])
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
    return ← mod.proofInstantiateVC (← mkDoesNotThrowVC mod act.name act.declarationKind .primary)
  unless mod.checkableInvariants.any (·.name == propertyId.getId) do
    throwErrorAt propertyId "unknown invariant `{propertyId.getId}`"
  let vc ← match style with
    | .wp => mkMeetsSpecificationIfSuccessfulClauseVC mod act.name act.declarationKind propertyId.getId .primary
    | .tr => mkMeetsSpecificationIfSuccessfulClauseTrVC mod act.name act.declarationKind propertyId.getId .primary
  mod.proofInstantiateVC vc

private def addInvariantDischargers (mgr : VCManager VCMetadata SmtResult) (vcId : VCId)
    (tacticTerm : Term) (actName : Name) (suffix : String) : CommandElabM (VCManager VCMetadata SmtResult) := do
  let mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm tacticTerm actName (nameSuffix := suffix))
  mgr.addGrindDischarger vcId (← `(by unveil <;> grind))

/-- Generate doesNotThrow VCs for all actions.
    These VCs check that actions don't throw exceptions assuming the invariants hold. -/
def Module.generateDoesNotThrowVCs (mod : Module) : CommandElabM Unit := do
  let actsToCheck := mod.actsToCheck
  let wpTactic ← `(by veil_solve_wp_doesnotthrow)
  -- Prepare VC data outside the lock
  let vcData ← actsToCheck.mapM fun act => do
    let vc ← mkDoesNotThrowVC mod act.name act.declarationKind InductionVCKind.primary
    return (act, ← mod.proofInstantiateVC vc, ← mod.proofInstantiateDischarger vc wpTactic)
  -- Add all VCs atomically
  Verifier.withVCManager fun ref => do
    for (act, vc, tac) in vcData do
      let mgr ← ref.get
      let (mgr, vcId) := mgr.addVC vc {} #[]
      let mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm tac act.name (nameSuffix := "_WP"))
      ref.set mgr

open Meta in
/-- The action and every binder are shared by all of its clause VCs with the
same parameter telescope. Elaborate one such VC, then recover the other
clause applications directly from the assembled conjunction. -/
private def frameClauseTargets (sample : VCStatement) : TermElabM (NameMap Expr) := do
  forallTelescope (← sample.type) fun params target => do
    let_expr VeilM.meetsSpecificationIfSuccessfulAssuming _ _ _ _ _ _ pre _ := target
      | return {}
    let some preName := pre.getAppFn.constName? | return {}
    let conjunction := (← getConstInfoDefn preName).value.beta pre.getAppArgs
    lambdaBoundedTelescope conjunction 2 fun states body => do
      let mut remaining := body
      let mut targets := {}
      repeat
        let and? := remaining.and?
        let clause := (and?.map Prod.fst).getD remaining
        let post := clause.getBoundedAppFn 2
        if let some name := post.getAppFn.constName? then
          if clause == mkAppN post states then
            targets := targets.insert name (← mkForallFVars params (mkApp target.appFn! post))
        let some (_, tail) := and? | break
        remaining := tail
      return targets

/-- Generate invariant preservation VCs for all actions × invariant clauses.
    These VCs check that each action preserves each invariant clause. -/
def Module.generateInvariantVCs (mod : Module) : CommandElabM Unit := do
  let actsToCheck := mod.actsToCheck
  let wpTactic ← `(by veil_solve_wp)
  let trTactic ← `(by veil_solve_tr)
  let env ← getEnv
  let ns ← getCurrNamespace
  let nf := mod.mutableComponents.size
  let frameEnabled := veil.frame.get (← getOptions) && env.contains (ns ++ frameTheoremName)
  let reads := mod.checkableInvariants.map fun inv =>
    if frameEnabled then frameReads? env (ns ++ inv.name) (mod.immutableComponents.size + nf) else none
  -- Prepare all VC data outside the lock
  let vcData ← actsToCheck.foldlM (init := #[]) fun acc act => do
    let shape := if frameEnabled && !act.info.isTransition && !(act.info matches .initializer) then
      frameAction? env (ns ++ toExtName act.name) (ns ++ stateName) nf else none
    let mut result := acc
    -- Share one elaboration of the VC telescope across this action's frame
    -- workers. Extracted Decidable parameters can occur in different orders.
    let mut templates := #[]
    for (invClause, i) in mod.checkableInvariants.zipIdx do
      let trPrimary := act.info.isTransition
      let wpVC ← mkMeetsSpecificationIfSuccessfulClauseVC mod act.name
        act.declarationKind invClause.name
        (if trPrimary then InductionVCKind.alternative else InductionVCKind.primary)
      let trVC ← mkMeetsSpecificationIfSuccessfulClauseTrVC mod act.name
        act.declarationKind invClause.name
        (if trPrimary then InductionVCKind.primary else InductionVCKind.alternative)
      let mut target? := none
      if shape.any (fun plan => reads[i]!.any (fun used =>
          plan.changed.all (fun j => !used.contains (nf - 1 - j)))) then
        -- Frame the VC as registered: with `prove_on_instantiation` that is the
        -- instantiated statement, not the generic one.
        let instVC ← mod.proofInstantiateVC wpVC
        let (targets, cache) ← match templates.find? (fun (params, _) => params == instVC.params) with
          | some (_, targets) => pure (targets, templates)
          | none => do
            let targets ← try liftTermElabM <| frameClauseTargets instVC.toVCStatement
              catch ex =>
                if ex.isInterrupt then throw ex
                pure {}
            pure (targets, templates.push (instVC.params, targets))
        templates := cache
        target? := targets.find? (ns ++ invClause.name)
      result := result.push (act, wpVC, trVC, trPrimary, target?)
    return result
  -- Add all VCs atomically
  -- With `prove_on_instantiation`, VCs are stated on the instantiation and each
  -- discharger proves the generic (or partly instantiated) VC first.
  let vcData ← vcData.mapM fun (act, wpVC, trVC, trPrimary, target?) => do
    let wpTac ← mod.proofInstantiateDischarger wpVC wpTactic
    let trTac ← mod.proofInstantiateDischarger trVC trTactic
    return (act, ← mod.proofInstantiateVC wpVC, ← mod.proofInstantiateVC trVC, trPrimary, wpTac, trTac, target?)
  Verifier.withVCManager fun ref => do
    for (act, wpVC, trVC, trPrimary, wpTactic, trTactic, target?) in vcData do
      let mgr ← ref.get
      let mgr ←
        if trPrimary then do
          -- Actions written in `transition` syntax should be proved in their
          -- native two-state form first.  The WP VC still exists as the
          -- fallback, but it no longer drives the normal path for these actions.
          let (mgr, trVCId) := mgr.addVC trVC {} #[]
          let mgr ← addInvariantDischargers mgr trVCId trTactic act.name "_TR"
          let (mgr, wpVCId) := mgr.addAlternativeVC wpVC trVCId #[]
          addInvariantDischargers mgr wpVCId wpTactic act.name "_WP"
        else do
          -- Ordinary actions keep the existing WP-first behavior.  TR remains a
          -- fallback counterexample/proof route if the WP VC fails.
          let (mgr, wpVCId) := mgr.addVC wpVC {} #[]
          let mgr ← match target? with
            | some goalType =>
              mgr.addProofDischarger wpVCId (← `(by veil_frame)) "FRAME" (some (mkFrameProof mod goalType))
            | none => pure mgr
          let mgr ← addInvariantDischargers mgr wpVCId wpTactic act.name "_WP"
          let (mgr, trVCId) := mgr.addAlternativeVC trVC wpVCId #[]
          addInvariantDischargers mgr trVCId trTactic act.name "_TR"
      ref.set mgr

/-- Generate all VCs (both doesNotThrow and invariant preservation). -/
def Module.generateVCs (mod : Module) : CommandElabM Unit := do
  mod.generateDoesNotThrowVCs
  mod.generateInvariantVCs

end Veil
