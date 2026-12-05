module

public meta import Lean
public meta import Veil.Frontend.DSL.Module.Representation
public meta import Veil.Frontend.DSL.Module.Util
public meta import Veil.Frontend.DSL.Infra.EnvExtensions
public meta import Veil.Frontend.DSL.Infra.Metadata
public meta import Veil.Util.Meta
public meta import Veil.Core.Tools.Verifier.Server
public import Veil.Frontend.DSL.Action.Semantics.Theorems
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

private abbrev VCBinders := TSyntaxArray ``Lean.Parser.Term.bracketedBinder

private structure InductionParams where
  dependsOn : Std.HashSet Name
  extra : Array Parameter
  binders : VCBinders

/-- Shared only within the command that generates these VCs. Both the declarations and
the quotation context can differ when an interactive goal is rebuilt later. -/
private structure InductionContext where
  assumptions : Term
  invariants : Option Term
  baseParams : Array Parameter
  theoremParams : Std.HashSet Name → CommandElabM InductionParams

private def prepareInductionContext (mod : Module) (actions : Array ProcedureSpecification)
    (clauses : Array StateAssertion) : CommandElabM InductionContext := do
  let preparePredicate (name : Name) := do
    let some decl := mod._derivedDefinitions[name]? | throwError "missing derived definition {name}"
    let args ← mod.declarationAllArgs name decl.declarationKind
    return (← `(term| (@$(mkIdent name) $args*)), decl.extraParams)
  let (assumptions, assExtras) ← preparePredicate assembledAssumptionsName
  -- An initializer has no invariant precondition and can be checked before invariants are assembled.
  let (invariants, invExtras) ←
    if actions.all (·.info == .initializer) then
      pure (none, #[])
    else
      let (term, extras) ← preparePredicate assembledInvariantsName
      pure (some term, extras)
  let mut extras : Std.HashMap Name (Array Parameter) := {}
  for (name, ps) in #[(assembledAssumptionsName, assExtras), (assembledInvariantsName, invExtras)] do
    if !ps.isEmpty then extras := extras.insert name ps
  for act in actions do
    if !act.extraParams.isEmpty then extras := extras.insert act.name act.extraParams
  for clause in clauses do
    if !clause.extraParams.isEmpty then extras := extras.insert clause.name clause.extraParams
  let baseParams ← mod.declarationBaseParams (.derivedDefinition .theoremLike {})
  let baseBinders ← baseParams.mapM (·.binder)
  let cache ← IO.mkRef ({} : Std.HashMap (Array Name) (Array Parameter × VCBinders))
  return {
    assumptions, invariants, baseParams
    theoremParams := fun dependsOn => do
      -- The derived-definition builder visits dependencies in this order and retains the
      -- first parameter of each name. Only declarations contributing extras affect the result.
      let key := dependsOn.toArray.filter extras.contains
      if let some (extra, binders) := (← cache.get)[key]? then return { dependsOn, extra, binders }
      let extra := Parameter.deduplicateByName (key.flatMap (extras[·]!))
      let binders := baseBinders ++ (← extra.mapM (·.binder))
      cache.modify (·.insert key (extra, binders))
      return { dependsOn, extra, binders }
  }

private structure InductionAction where
  name : Name
  binders : VCBinders
  wp : Term
  tr : Term
  precondition : Term
  baseDeps : Array Name

private def prepareInductionAction (mod : Module) (ctx : InductionContext)
    (act : ProcedureSpecification) : CommandElabM InductionAction := do
  let ((_, modArgs), (binders, actArgs)) ← mod.declarationSplitBindersArgs act.name act.declarationKind
  let ext := toExtName act.name
  let baseDeps := #[act.name, assembledAssumptionsName]
  let initializer := act.info == .initializer
  let precondition ← if initializer then
      `(term| (fun _ _ => $(mkIdent ``True)))
    else
      ctx.invariants.getDM (throwError "missing invariant precondition for {act.name}")
  return {
    name := act.name, binders
    wp := ← `(term| (@$(mkIdent ext) $modArgs* $actArgs*))
    tr := ← `(term| (@$(mkIdent (toTransitionName ext)) $modArgs* $actArgs*))
    precondition
    baseDeps := if initializer then baseDeps else baseDeps.push assembledInvariantsName
  }

private def mkVCForSpecTheorem (ctx : InductionContext) (act : InductionAction)
    (params : InductionParams)
    (propertyName specName vcName : Name) (vcKind : InductionVCKind)
    (style : VCStyle := .wp) (isAssertionCheck := false) (extraBinders : VCBinders := #[])
    (extraTerms : Array Term := #[]) : CommandElabM (VCData VCMetadata) := do
  let actionTerm := match style with | .wp => act.wp | .tr => act.tr
  return {
    name := vcName
    params := params.binders
    statement := ← expandTermMacro $ ← `(term|
      forall? $act.binders* $extraBinders*,
        $(mkIdent specName) $actionTerm $ctx.assumptions $act.precondition $extraTerms:term*
    )
    metadata := .induction {
      kind := vcKind, style, «action» := act.name, property := propertyName
      isAssertionCheck
      baseParams := ctx.baseParams, extraParams := params.extra, stmtDerivedFrom := params.dependsOn
    }
  }

/-- Actions and initializers for which the verifier builds obligations. -/
private def Module.actsToCheck (mod : Module) : Array ProcedureSpecification :=
  mod.procedures.filter (fun s => match s.info with
    | .action _ _ | .initializer => true
    | .procedure _ => false)

private inductive InductionGoal where
  | assertionCheck (actName : Name)
  | preservation (actName clause : Name) (style : VCStyle)
  deriving BEq, Hashable

private def InductionGoal.preferredName : InductionGoal → Name
  | .assertionCheck act => Name.mkSimple s!"{act}_doesNotThrow"
  | .preservation act clause .wp => Name.mkSimple s!"{act}_{clause}"
  | .preservation act clause .tr => Name.mkSimple s!"{act}_{clause}_tr"

private abbrev InductionTheoremNames := Std.HashMap InductionGoal Name

/-- Keep the familiar theorem names wherever they are free in the finalized specification.
Assertion checks take priority, followed by WP proofs and then their TR companions. Reserve
every preferred name before assigning suffixes so a collision cannot displace an unrelated VC.
Lean theorems supplied by the user can still occupy these names as exact proof witnesses. -/
private def Module.inductionTheoremNames (mod : Module) : InductionTheoremNames := Id.run do
  let actions := mod.actsToCheck.map (·.name)
  let clauses := mod.checkableInvariants.map (·.name)
  let mut goals := actions.map InductionGoal.assertionCheck
  for style in [VCStyle.wp, .tr] do
    for actName in actions do
      for clause in clauses do
        goals := goals.push (.preservation actName clause style)
  let preferredNames := Std.HashSet.ofList (goals.toList.map InductionGoal.preferredName)
  let mut used : Std.HashSet Name := {}
  let mut names := {}
  for goal in goals do
    let preferred := goal.preferredName
    let mut name := preferred
    if mod.isDeclared name || used.contains name then
      let mut i := 1
      repeat
        name := preferred.appendAfter s!"_{i}"
        if !mod.isDeclared name && !preferredNames.contains name && !used.contains name then break
        i := i + 1
    used := used.insert name
    names := names.insert goal name
  return names

private def mkDoesNotThrowVC (names : InductionTheoremNames) (ctx : InductionContext) (act : InductionAction)
    : CommandElabM (VCData VCMetadata) := do
  let deps := ({} : Std.HashSet Name).insertMany act.baseDeps
  mkVCForSpecTheorem ctx act (← ctx.theoremParams deps) `doesNotThrow
    ``VeilM.doesNotThrowAssuming_ex names[InductionGoal.assertionCheck act.name]! .primary
    (isAssertionCheck := true)
    (extraBinders := #[← `(bracketedBinder| ($exception:ident : Int))])
    (extraTerms := #[← `(term| $exception:ident)])

private def prepareInvariantClause (mod : Module) (clause : StateAssertion) : CommandElabM Term := do
  let args ← mod.declarationAllArgs clause.name clause.declarationKind
  `(term| (@$(mkIdent clause.name) $args*))

private def InductionAction.clauseParams (act : InductionAction) (ctx : InductionContext)
    (clause : Name) : CommandElabM InductionParams :=
  ctx.theoremParams (({clause} : Std.HashSet Name).insertMany act.baseDeps)

private def mkInvariantClauseVC (names : InductionTheoremNames) (ctx : InductionContext) (act : InductionAction) (params : InductionParams)
    (clause : Name) (post : Term) (style : VCStyle) (vcKind : InductionVCKind)
    : CommandElabM (VCData VCMetadata) := do
  let specName := match style with
    | .wp => ``VeilM.meetsSpecificationIfSuccessfulAssuming
    | .tr => ``Transition.meetsSpecificationIfSuccessfulAssuming
  mkVCForSpecTheorem ctx act params clause specName
    names[InductionGoal.preservation act.name clause style]! vcKind style (extraTerms := #[post])

/-! ## Module VC Generation -/

-- NOTE: This function could be the private helper of `elabProveVeilInvariantGoal`,
-- but it's here to use the `private` definitions in this module.
/-- Rebuild an interactive goal from the specification in the current environment,
using the same builders as automatic verification, rather than the mutable manager. -/
def Module.mkInvariantGoalVC (mod : Module) (actionId propertyId : Ident)
    (style : VCStyle) : CommandElabM (VCData VCMetadata) := do
  let some act := mod.actsToCheck.find? (·.name == actionId.getId)
    | throwErrorAt actionId "unknown action or initializer `{actionId.getId}`"
  let names := mod.inductionTheoremNames
  if propertyId.getId == `doesNotThrow then
    unless style == .wp do
      throwErrorAt propertyId "`doesNotThrow` only supports `using wp`"
    let ctx ← prepareInductionContext mod #[act] #[]
    return ← mkDoesNotThrowVC names ctx (← prepareInductionAction mod ctx act)
  let some clause := mod.checkableInvariants.find? (·.name == propertyId.getId)
    | throwErrorAt propertyId "unknown invariant `{propertyId.getId}`"
  let ctx ← prepareInductionContext mod #[act] #[clause]
  let prepared ← prepareInductionAction mod ctx act
  mkInvariantClauseVC names ctx prepared (← prepared.clauseParams ctx clause.name) clause.name
    (← prepareInvariantClause mod clause) style .primary

/-- Generate doesNotThrow VCs for all actions.
    These VCs check that actions don't throw exceptions assuming the invariants hold. -/
def Module.generateDoesNotThrowVCs (mod : Module) : CommandElabM Unit := do
  let actsToCheck := mod.actsToCheck
  if actsToCheck.isEmpty then
    return ← Verifier.withVCManager fun _ => pure ()
  let names := mod.inductionTheoremNames
  let wpTactic ← `(by veil_solve_wp_doesnotthrow)
  -- Prepare VC data outside the lock
  let ctx ← prepareInductionContext mod actsToCheck #[]
  let vcData ← actsToCheck.mapM fun act =>
    return (act, ← mkDoesNotThrowVC names ctx (← prepareInductionAction mod ctx act))
  -- Add all VCs atomically
  Verifier.withVCManager fun ref => do
    for (act, vc) in vcData do
      let mgr ← ref.get
      let (mgr, vcId) := mgr.addVC vc {} #[]
      let mgr ← mgr.mkAddDischarger vcId (VCDischarger.fromTerm wpTactic act.name (nameSuffix := "_WP"))
      ref.set mgr

/-- WP clauses try framing first. TR clauses go directly to the TR solver. -/
private def addInvariantDischargers (mgr : VCManager VCMetadata SmtResult) (id : VCId)
    (vc : VCData VCMetadata) (frame : FrameDischarger) : CommandElabM (VCManager VCMetadata SmtResult) := do
  let .induction info := vc.metadata | throwError "expected an induction VC"
  match info.style with
  | .wp =>
    let mgr ← if veil.frame.get (← getOptions) then
      mgr.addProofDischarger id (← `(by veil_frame)) "FRAME" (some (frame.proveInvariant vc))
    else pure mgr
    mgr.mkAddDischarger id (VCDischarger.fromTerm (← `(by veil_solve_wp)) info.action (nameSuffix := "_WP"))
  | .tr =>
    mgr.mkAddDischarger id (VCDischarger.fromTerm (← `(by veil_solve_tr)) info.action (nameSuffix := "_TR"))

/-- Transport the proof under exactly the module and action parameters shared
by the two VC statements. Locality proofs are required only when converting a
WP proof to a TR proof for an action declared with `transition`. -/
private def convertInvariantProof (externalAction : Name) (nativeTransition : Bool)
    (sourceStyle : VCStyle) (source statement : Expr) : TermElabM Expr :=
  Meta.forallTelescope statement fun xs goal => do
    let h := mkAppN source xs
    let trGoal ← if sourceStyle == .wp then pure goal else Meta.inferType h
    let proof ← match_expr trGoal with
      | Transition.meetsSpecificationIfSuccessfulAssuming _ _ tr assu pre post => do
        if nativeTransition then
          let trTerm ← exprToSyntax tr
          let sourceProof ← exprToSyntax h
          if sourceStyle == .tr then
            let term ← `(term| Transition.wp_of_invariant $trTerm $sourceProof)
            withoutErrToSorry <| elabTermAndSynthesize term goal
          else
            -- Run the locality goals without tactic recovery. An unsolved equality
            -- must prevent publication of the TR theorem. Strip `decide p = true`
            -- before rewriting `p`, which can occur in a dependent Decidable argument.
            let trName := toTransitionName externalAction
            let tac ← `(tacticSeq|
              refine Transition.invariant_of_wp $trTerm $sourceProof ?_ ?_ <;> intros <;>
                simp -failIfUnchanged only [$(mkCIdent trName):ident, ↓ decide_eq_true_eq,
                  invSimp, ghostRelSimp, substateSimp])
            let target ← Meta.mkFreshExprSyntheticOpaqueMVar goal
            let remaining ← Tactic.run target.mvarId! (Tactic.withoutRecover <| Tactic.evalTactic tac)
            unless remaining.isEmpty do
              throwError "could not prove substate locality for `{externalAction}`{indentD (goalsToMessageData remaining)}"
            instantiateMVars target
        else
          let derived := mkAppN (mkConst (toDerivedEqName externalAction)) tr.getAppArgs
          let iff ← Meta.mkAppM ``VeilM.invariant_iff_transition #[derived, assu, pre, post]
          Meta.mkAppM (if sourceStyle == .wp then ``Iff.mp else ``Iff.mpr) #[iff, h]
      | _ => throwError "expected a transition invariant for `{externalAction}`, got{indentExpr trGoal}"
    Meta.mkLambdaFVars xs (← instantiateMVars proof)

/-- Generate invariant preservation VCs for all actions × invariant clauses.
    These VCs check that each action preserves each invariant clause. -/
def Module.generateInvariantVCs (mod : Module) : CommandElabM Unit := do
  let actsToCheck := mod.actsToCheck
  let clauses := mod.checkableInvariants
  if actsToCheck.isEmpty || clauses.isEmpty then
    return ← Verifier.withVCManager fun _ => pure ()
  let names := mod.inductionTheoremNames
  -- Build the statements outside the manager lock.
  let ctx ← prepareInductionContext mod actsToCheck clauses
  let posts ← clauses.mapM fun clause => return (clause.name, ← prepareInvariantClause mod clause)
  let vcData ← actsToCheck.foldlM (init := #[]) fun acc act => do
    let frame ← FrameDischarger.forAction act.info
    let trPrimary := act.info.isTransition
    let mut result := acc
    let prepared ← prepareInductionAction mod ctx act
    for (clause, post) in posts do
      let params ← prepared.clauseParams ctx clause
      let wpVC ← mkInvariantClauseVC names ctx prepared params clause post .wp
        (if trPrimary then InductionVCKind.alternative else InductionVCKind.primary)
      let trVC ← mkInvariantClauseVC names ctx prepared params clause post .tr
        (if trPrimary then InductionVCKind.primary else InductionVCKind.alternative)
      let convert := convertInvariantProof (mod.name ++ toExtName act.name) trPrimary
      let wpVariant := { trVC.toVCStatement with ofProof := convert .wp : VCTheoremVariant }
      let trVariant := { wpVC.toVCStatement with ofProof := convert .tr : VCTheoremVariant }
      let wpVC := { wpVC with variant? := some wpVariant }
      let trVC := { trVC with variant? := some trVariant }
      -- Relational actions try TR first; ordinary actions and initializers try WP first.
      let (primary, alternative) := if trPrimary then (trVC, wpVC) else (wpVC, trVC)
      result := result.push (primary, alternative, frame)
    return result
  Verifier.withVCManager fun ref => do
    for (primary, alternative, frame) in vcData do
      let (mgr, id) := (← ref.get).addVC primary {} #[]
      let mgr ← addInvariantDischargers mgr id primary frame
      let (mgr, altId) := mgr.addAlternativeVC alternative id #[]
      ref.set (← addInvariantDischargers mgr altId alternative frame)

/-- Generate all VCs (both doesNotThrow and invariant preservation). -/
def Module.generateVCs (mod : Module) : CommandElabM Unit := do
  mod.generateDoesNotThrowVCs
  mod.generateInvariantVCs

end Veil
