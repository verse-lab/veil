module

public meta import Veil.Frontend.DSL.Action.Semantics.Theorems
public meta import Veil.Liveness.LentilBridge
public meta import Veil.Liveness.ProofModeExtensions
public meta import Veil.Frontend.DSL.Tactic
public meta import Veil.Frontend.DSL.Module.Names
public meta import Veil.Frontend.DSL.Util
public meta import Veil.Frontend.DSL.Infra.EnvExtensions
public meta import Veil.Frontend.DSL.Module.Util.Basic
public meta import Veil.Util.Theorems

/-! # Tactics for Liveness Proofs

-/

public meta section

open Lentil Lean Elab Tactic Meta

namespace Veil.Liveness

open Veil

/-! ## Hypothesis-finding helpers -/

/-- Find the first hypothesis whose type **contains** a constant with the given name
    anywhere in the expression tree. Returns `none` if not found. -/
private def findHypContainingConst (nm : Name) : TacticM (Option FVarId) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.find? (fun e => e.isConstOf nm) |>.isSome then
      return some ldecl.fvarId
  return none

/-- Find all hypotheses whose type **contains** a constant with the given name
    anywhere in the expression tree. -/
private def findHypsContainingConst (nm : Name) : TacticM (Array FVarId) := do
  let lctx ← getLCtx
  let mut hyps := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.find? (fun e => e.isConstOf nm) |>.isSome then
      hyps := hyps.push ldecl.fvarId
  return hyps

/-- Find the first hypothesis whose type's **head function** (outermost applied constant,
    after stripping foralls) is the given constant. Returns `none` if not found. -/
private def findHypHeadedByConst (nm : Name) : TacticM (Option FVarId) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    -- Strip leading foralls
    let body := ty.getForallBody
    if body.getAppFn'.isConstOf nm then
      return some ldecl.fvarId
  return none

/-- Whether `e` mentions a step of one of the transitions `trs` (`a.ext.tr`): an occurrence that is not in
`Lentil.enabled` or `Transition.enabled`. -/
private def mentionsStepOf (trs : Array Name) (e : Expr) : Bool :=
  (e.findExt? fun
    | .const n _ => if trs.contains n then .found else .visit
    | t@(.app ..) =>
      let fn := t.getAppFn
      if fn.isConstOf ``Lentil.enabled || fn.isConstOf ``Transition.enabled then .done else .visit
    | _ => .visit).isSome

/-- Find the first hypothesis that mentions a step of the transition `nm` (`mentionsStepOf`). A hypothesis that
mentions only its enabledness, as `Lentil.enabled (a.ext.tr …) s`, does not count. -/
private def findHypWithStepOf (nm : Name) : TacticM (Option FVarId) := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if mentionsStepOf #[nm] (← instantiateMVars ldecl.type) then
      return some ldecl.fvarId
  return none

private def getHypDeclByFinding (finder : Name → TacticM (Option FVarId)) (nm : Name) : TacticM (Option LocalDecl) := do
  let fullName ← resolveGlobalConstNoOverloadCore nm
  let some fv ← finder fullName | return none
  fv.getDecl

private def getHypDeclsByFinding (finder : Name → TacticM (Array FVarId)) (nm : Name) : TacticM (Array LocalDecl) := do
  let fullName ← resolveGlobalConstNoOverloadCore nm
  let fvs ← finder fullName
  fvs.mapM fun fv => fv.getDecl

private def localContextOrTargetContainsAnyConst (consts : Array Name) : TacticM Bool := do
  let resolved ← consts.mapM resolveGlobalConstNoOverloadCore
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  if exprContainsAnyConst resolved target then
    return true
  goal.withContext do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if exprContainsAnyConst resolved ty then
      return true
  return false
where
  exprContainsAnyConst (consts : Array Name) (e : Expr) : Bool :=
    let usedConsts := e.getUsedConstantsAsSet
    consts.any usedConsts.contains

/-- Find a hypothesis using `finder` on `findName`, then apply the transition
    abstraction theorem `trAbsName` to it and `veil_dsimp only`.
    Returns `true` if a matching hypothesis was found and narrowed. -/
private def applyTransitionAbstract
    (finder : Name → TacticM (Option FVarId))
    (findName trAbsName : Name) : DesugarTacticM Bool := veilWithMainContext do
  let some hyp ← getHypDeclByFinding finder findName | return false
  let hypId := mkIdent hyp.userName
  let trAbsName ← resolveGlobalConstNoOverloadCore trAbsName
  let trAbsId := Lean.mkIdent trAbsName
  -- Transition abstraction theorems also have explicit module/state parameters.
  let arity ← forallTelescope (← getConstInfo trAbsName).type fun xs _ =>
    return (← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit).size
  let args ← Array.replicate (arity - 1) <$> `(term| _)
  veilEvalTactic (← `(tactic| replace $hypId:ident := $trAbsId $args* $hypId ; veil_dsimp only at $hypId:ident))
  return true

/-! ## Proof pipeline overview

After reducing temporal proof obligations to the safety fragment, the common
liveness proof pipeline follows these steps:

1. **Narrow**: Unfold `NextStep` to `NextTr`, apply transition weakening
   theorems (`.tr_abstract`) to hypotheses containing `NextTr` or specific actions, rewrite `Invariants`
   with `core_simplified_eq`, simplify enabledness with `enabledSimp`, apply
   `LocalRProp.core_eq`, and simplify assumptions with `invSimp`.
2. **Generalize**: Concretize abstract state and fields
   (`__veil_concretize_state_wp`, `__veil_concretize_fields_wp_onepass`).
3. **Unfold**: Unfold `Invariants.core_simplified` and `LocalRProp.core`
   definitions, plus field label coercions.
4. **Neutralize**: Normalize decidable instances
   (`__veil_neutralize_decidable_inst`).
5. **Simplify**: Apply Classical simplification with `invSimp`, `smtSimp`,
   `ghostRelSimp` (via `elabSimplifyBeforeConcretizeWp`).
6. **FOL**: First-order logic simplification (`veil_fol !`).
7. **SMT**: Discharge remaining goals with SMT (`veil_smt`).
-/

/-! ## Syntax registration

Internal sub-tactics use `__` prefix. -/

syntax "__liveness_drop_init" : tactic
syntax "__liveness_drop_invariants" : tactic
syntax "__liveness_reduce_to_safety" : tactic
syntax "__liveness_narrow_localrprop" : tactic
-- syntax "__liveness_narrow_next" : tactic
syntax "__liveness_narrow_enabled" : tactic
syntax "__liveness_narrow_invariants" : tactic
syntax "__liveness_narrow_assumptions" : tactic
syntax "__liveness_unfold_assumptions_core" : tactic
syntax "__liveness_unfold_invariants_core" : tactic
syntax "__liveness_narrow_init" : tactic
syntax "__liveness_narrow_action" : tactic
syntax "__unveil_temporal_prepare_premises" : tactic
syntax "__veil_temporal_clear_implied_next_step" : tactic

/-- Unveil a temporal proof obligation into a field-exposed first-order shape.
This tactic is intended only for goals that can obviously be reduced by
`tfinite_window` to facts about states in a finite prefix of one trace.
It works on the main goal. A conjunction, such as `◯ ⌜ P ∧ Q ⌝`, becomes one goal per
conjunct, and each of them is unveiled. An action formula, such as the group `a ∨ b` in
`𝒲ℱ (a ∨ b)`, is unfolded into its actions: `Enabled (a ∨ b)` becomes `Enabled a ∨ Enabled b`,
and a step of the group becomes one goal per action.
In the default proof mode, unused action parameters disappear from enabledness. For example,
`Enabled (send ·)` reduces to `pending` when the guard of `send dst` only checks `pending`.
Over the module's abstract state (`prove_temporal_by (abstract)`), it unfolds the module's
declarations instead of narrowing, see `elabUnveilTemporal`. -/
syntax (name := unveil_temporal) "unveil_temporal" : tactic

/-- `unveil_temporal`, but a step of an action is unveiled through the WP of the action
(`VeilM.post_of_step_wp`) instead of its transition relation. The WP leaves out the fields that
the action does not change, so the goals have no frame.
A `NextStep` premise becomes one goal per action.
A `NextStep` premise is cleared when the step of an action between the same states implies it,
as in `unveil_temporal`.
A goal whose step has no WP, such as the step of a native `transition`, is unveiled as by
`unveil_temporal`.
When no goal gets a WP, for example since another premise mentions the post-state, the whole
goal is unveiled as by `unveil_temporal`.
`set_option trace.veil.unveilTemporalWp true` shows which goals got a WP.
The goals keep the fields as reads of the states, as `FieldRepresentation.get (getFrom s).f n`,
which suits `grind`.
Over the module's abstract state (`prove_temporal_by (abstract)`), this is `unveil_temporal`. -/
syntax (name := unveil_temporal_wp) "unveil_temporal_wp" : tactic

/-- Solve a temporal proof obligation by unveiling it, then running FOL-ization and `veil_solve`.
Over the module's abstract state (`prove_temporal_by (abstract)`), it unfolds the module's
declarations instead of narrowing, see `elabUnveilTemporal`. -/
syntax (name := veil_solve_temporal) "veil_solve_temporal" : tactic

/-! ## Step 1: Dropping conjuncts from the behavior

These run inside Lentil's proof mode (the goal is an `Entails` sequent).
They find the proof-mode hypothesis whose pred contains `Init` /
`Invariants` and clear it with `tclear`. Self-skip if no match. -/

private def keepHypsByContainingConsts (consts : List Name) : DesugarTacticM Unit :=
  veilWithMainContext do
    let names ← findTemporalHypsContaining consts
    unless names.isEmpty do
      let idents := names.toArray.map (fun n => Lean.mkIdent (Lean.Name.mkSimple n))
      veilEvalTactic (← `(tactic| tclear *- $[$idents:ident]*))

/-
/-- Drop the proof-mode hypothesis containing `Init` (typically `⌜Init⌝`). -/
def elabLivenessDropInit : DesugarTacticM Unit :=
  dropHypsByContainingConsts [assembledInitName]

/-- Drop the proof-mode hypothesis containing `Invariants` (typically `□⌜Invariants⌝`). -/
def elabLivenessDropInvariants : DesugarTacticM Unit :=
  dropHypsByContainingConsts [assembledInvariantsName]
-/

/-! ## Step 1b: Reduce to safety fragment -/

/-- Introduce finite-window premises, repeatedly split conjunction goals, and
    introduce any implication premises exposed by those splits. This lets later
    narrowing see facts such as `act.ext.tr` when the original goal looked like
    `_ ∧ (act.ext.tr → _)`. -/
def elabUnveilTemporalPreparePremises : DesugarTacticM Unit := veilWithMainContext do
  veilEvalTactic (← `(tacticSeq|
    intros
    expose_names
    repeat' ((apply And.intro) <;> intros <;> expose_names)))

-- FIXME: This is outdated
/-- Reduce a temporal goal to the safety fragment using `tsplit_by_persistency`
    (which peels `□` off the persistent proof-mode hyps for the non-persistent
    goal subgoal), then `texit; tfinite_window` to land in first-order. -/
def elabLivenessReduceToSafety : DesugarTacticM Unit := veilWithMainContext do
  veilEvalTactic (← `(tacticSeq|
    tsplit_by_persistency
    tsimp -$(mkIdent `failIfUnchanged) only [$(mkIdent ``Lentil.always_implies):ident,
      ← $(mkIdent ``Lentil.always_and):ident, $(mkIdent ``Lentil.and_imp):ident]
    tmonotone
    trevert_all
    tfinite_window))
  elabUnveilTemporalPreparePremises

/-! ## Finding-based narrowing tactics (Step 2)

All of the following tactics internally search the local context.
If nothing matching is found, they act as `skip` (no error, no effect).

They use `DesugarTacticM` following the convention in `Veil/Frontend/DSL/Tactic.lean`,
and call `veilEvalTactic` (not `evalTactic`) so that sub-steps are recorded for
desugaring when `set_option veil.desugarTactic true`. -/

/-- Find hypothesis headed by `Assumptions` and rewrite using `Assumptions.core_simplified_eq`.
    Self-skips if no such hypothesis is found. -/
def elabLivenessNarrowAssumptions : DesugarTacticM Unit := veilWithMainContext do
  let some hyp ← getHypDeclByFinding findHypHeadedByConst assembledAssumptionsName | return
  let coreSimplifiedEq ← Lean.mkIdent <$> (resolveGlobalConstNoOverloadCore <| toCoreSimplifiedEqName assembledAssumptionsName)
  veilEvalTactic (← `(tactic| rw [$coreSimplifiedEq:ident] at $(mkIdent hyp.userName):ident))

/-- Apply `LocalRProp.core_eq` as a simp lemma to narrow `LocalRProp` instances
    to their `core` form. Automatically collects module parameters from the
    current module to construct `@LocalRProp.core_eq param1 param2 ...`. -/
def elabLivenessNarrowLocalRProp : DesugarTacticM Unit := veilWithMainContext do
  let mod ← getCurrentModule (errMsg := "liveness_narrow_localrprop: not inside a Veil module")
  let coreEq ← Lean.mkIdent <$> resolveGlobalConstNoOverloadCore (localRPropTCName ++ `core_eq)
  let paramIds : Array Ident := mod.parameters.map fun p => mkIdent p.name
  let term ← `(@$coreEq $paramIds*)
  veilEvalTactic (← `(tactic| veil_simp only [$term:term] at *))

-- /-- Find hypothesis containing `NextStep`/`NextTr` and apply `Next.tr_abstract` + `veil_dsimp only`.
--     Self-skips if no such hypothesis is found. -/
-- def elabLivenessNarrowNext : DesugarTacticM Unit := do
--   let _ ← applyTransitionAbstract findHypContainingConst
--     assembledNextTrName (toTransitionAbstractName assembledNextName)

/-- If the local context or target mentions enabledness, simplify using
    `enabledSimp` (including Lentil/Transition bridging and action-local enabled
    equations). Self-skips if no enabledness constant is present. -/
def elabLivenessNarrowEnabled : DesugarTacticM Unit := veilWithMainContext do
  let shouldSimplify ← localContextOrTargetContainsAnyConst
    #[``Lentil.tl_enabled, ``Lentil.enabled, ``Transition.enabled]
  if shouldSimplify then
    veilEvalTactic (← `(tactic| veil_simp only [$(mkIdent `enabledSimp):ident] at *))

/-- Find hypothesis headed by `Invariants` and rewrite using `Invariants.core_simplified_eq`.
    Self-skips if no such hypothesis is found. -/
def elabLivenessNarrowInvariants : DesugarTacticM Unit := veilWithMainContext do
  let some hyp ← getHypDeclByFinding findHypHeadedByConst assembledInvariantsName | return
  let coreSimplifiedEq ← Lean.mkIdent <$> (resolveGlobalConstNoOverloadCore <| toCoreSimplifiedEqName assembledInvariantsName)
  veilEvalTactic (← `(tactic| rw [$coreSimplifiedEq:ident] at $(mkIdent hyp.userName):ident))

/-- Find hypothesis headed by `Assumptions.core_simplified` and unfold it with
    `veil_dsimp only [Assumptions.core_simplified]`. Self-skips if not found. -/
def elabLivenessUnfoldAssumptionsCore : DesugarTacticM Unit := veilWithMainContext do
  let some hyp ← getHypDeclByFinding findHypHeadedByConst (toCoreSimplifiedName assembledAssumptionsName) | return
  let coreSimplId ← Lean.mkIdent <$> resolveGlobalConstNoOverloadCore (toCoreSimplifiedName assembledAssumptionsName)
  veilEvalTactic (← `(tactic| veil_dsimp only [$coreSimplId:ident] at $(mkIdent hyp.userName):ident))

-- FIXME: This is too specific (meaning only applies to `Invariants`); better merged
-- with some other handling
/-- Find hypothesis headed by `Invariants.core_simplified` and unfold it with
    `veil_dsimp only [Invariants.core_simplified]`. Self-skips if not found. -/
def elabLivenessUnfoldInvariantsCore : DesugarTacticM Unit := veilWithMainContext do
  let some hyp ← getHypDeclByFinding findHypHeadedByConst (toCoreSimplifiedName assembledInvariantsName) | return
  let coreSimplId ← Lean.mkIdent <$> resolveGlobalConstNoOverloadCore (toCoreSimplifiedName assembledInvariantsName)
  veilEvalTactic (← `(tactic| veil_dsimp only [$coreSimplId:ident] at $(mkIdent hyp.userName):ident))

/-- Find hypothesis containing `Init` and apply narrowing:
    unfold Init, cases σ_inhabited, apply initializer.ext.tr_abstract.
    Self-skips if no such hypothesis is found. -/
def elabLivenessNarrowInit : DesugarTacticM Unit := veilWithMainContext do
  let some hyp ← getHypDeclByFinding findHypContainingConst assembledInitName | return
  let hypId := mkIdent hyp.userName
  let initId ← Lean.mkIdent <$> resolveGlobalConstNoOverloadCore assembledInitName
  -- unfold Init at h ; cases σ_inhabited ; expose_names
  -- FIXME: Need better heuristic to find σ_inhabited
  let σ_inh := mkIdent `σ_inhabited
  veilEvalTactic (← `(tactic| unfold $initId at $hypId:ident ; cases $σ_inh:ident ; expose_names))
  -- apply initializer.ext.tr_abstract at h ; veil_dsimp only at h
  -- (After cases, the hypothesis name may have changed; re-find it)
  let _ ← applyTransitionAbstract findHypHeadedByConst
    (toTransitionName (toExtName initializerName)) (toTransitionAbstractName (toExtName initializerName))

/-- General handling of both `Next` and other non-`Init` actions. -/
def elabLivenessNarrowAction : DesugarTacticM Unit := veilWithMainContext do
  let mod ← getCurrentModule (errMsg := "liveness_narrow_action: not inside a Veil module")
  let nextStepHyps ← getHypDeclsByFinding findHypsContainingConst assembledNextStepName
  unless nextStepHyps.isEmpty do
    let nextStepHypIds := nextStepHyps.map fun hyp => mkIdent hyp.userName
    veilEvalTactic (← `(tactic| unfold $assembledNextStep:ident at $[$nextStepHypIds:ident]*))
  veilWithMainContext do
  let nextHyps ← getHypDeclsByFinding findHypsContainingConst assembledNextTrName
  let nextHyp? := nextHyps[0]?
  let duplicateNextHyps : Array Ident := nextHyps.drop 1 |>.map fun hyp => mkIdent hyp.userName
  unless duplicateNextHyps.isEmpty do
    veilEvalTactic (← `(tactic| clear $[$duplicateNextHyps:ident]*))
  let mut posActHyps : Array Name := #[]
  let mut negActHyps : Array (Name × Nat) := #[]
  let actions := mod.actions
  for (act, idx) in actions.zipIdx do
    -- NOTE: Here assume that an `act.ext.tr` will not appear in both positive and negative positions
    let nm := toTransitionName <| toExtName act.name
    -- A hypothesis `Enabled a`, after the finite window `Lentil.enabled (a.ext.tr …) s`, is no step of `a`
    let some hyp ← getHypDeclByFinding findHypWithStepOf nm | continue
    let ty ← instantiateMVars hyp.type
    if ty.getAppFn'.isConstOf ``Not then
      negActHyps := negActHyps.push (hyp.userName, idx)
    else
      posActHyps := posActHyps.push act.name
  -- Eventually, the negative ones will be cleared
  let toClear := negActHyps.map fun (nm, _) => mkIdent nm
  -- If `posActHyps` is not empty, then only consider them and throw `Next` and negative actions
  if (!posActHyps.isEmpty) || nextHyp?.isNone then
    -- NOTE: Usually there should be at most one action hypothesis, but here we handle all of them
    let toClear := if let some nextHyp := nextHyp? then toClear.push (mkIdent nextHyp.userName) else toClear
    unless toClear.isEmpty do
      veilEvalTactic (← `(tactic| clear $[$toClear:ident]*))
  unless posActHyps.isEmpty do
    for actName in posActHyps do
      let _ ← applyTransitionAbstract findHypHeadedByConst
        (toTransitionName (toExtName actName)) (toTransitionAbstractName (toExtName actName))
    return
  -- Otherwise, consider negative actions and `Next`
  let some nextHyp := nextHyp? | return
  -- Simplify `Next` first
  veilWithMainContext do
    let simps := #[labelCases, assembledNextTr]
    veilEvalTactic (← `(tactic| simp only [$[$simps:ident],*] at $(mkIdent nextHyp.userName):ident))
  -- Drop the branches in `Next` by `simp` with negative action hypotheses
  if !negActHyps.isEmpty then
    let simps := toClear ++ (#[``_root_.false_or, ``_root_.or_false].map Lean.mkCIdent)
    veilWithMainContext do
      veilEvalTactic (← `(tactic| (simp only [$[$simps:ident],*] at $(mkIdent nextHyp.userName):ident) ; clear $[$toClear:ident]* ))
  -- Keep "active" branches
  let activeIdxs := Array.range actions.size |>.filter fun i => negActHyps.all (fun (_, idx) => idx != i)
  -- Construct `Fin` indices directly and disable `Fin.reduceFinMk` below so their values
  -- reduce by projection rather than relying on numeral-coercion simp lemmas.
  -- Each index needs its own type because long list literals elaborate in `let`-bound chunks.
  let actionCount := Syntax.mkNatLit actions.size
  let activeIdxsList ← activeIdxs.mapM fun i =>
    `(term| (⟨$(Syntax.mkNatLit i), by decide⟩ : $(mkIdent ``Fin) $actionCount))
  let dsimps := #[``repeatedOrProp, ``List.map, ``List.reverse, ``List.reverseAux,
    ``List.foldr, ``IteratedPred.exists].map Lean.mkIdent
  -- Sometimes Lean has difficulty finding the theory argument, so need to provide it explicitly here
  -- FIXME: The following just uses the simplest heuristic
  veilWithMainContext do
    veilEvalTactic (← `(tactic|
      replace $(mkIdent nextHyp.userName):ident := $(mkIdent <| toTransitionAbstractName assembledNextName)
        ($environmentTheory := $environmentTheory)
        ($environmentState := $environmentState)
        ($(mkVeilImplementationDetailIdent `idxs) := [$activeIdxsList,*])
        ($(mkVeilImplementationDetailIdent `r₀) := $(mkIdent `th))
        _ _ $(mkIdent nextHyp.userName):ident ; dsimp [$[$dsimps:ident],*, -$(mkIdent ``Fin.reduceFinMk):ident] at $(mkIdent nextHyp.userName):ident))

/-! ## Unfolding over the module's abstract state

At `State (FieldAbstractType …)`, fields reduce to plain functions. Unfolding the module's
declarations exposes them directly, including for actions without a `tr_abstract` theorem. -/

private def resolveConst? (n : Name) : CoreM (Option Name) := do
  let [(name, _)] := (← resolveGlobalName n).filter (·.2.isEmpty) | return none
  return some name

/-- The idents of those of `names` that resolve in the current scope. -/
private def resolveIdents (names : Array Name) : CoreM (Array Ident) :=
  names.filterMapM fun n => return (← resolveConst? n).map mkIdent

/-- Whether the main goal is a proof-mode sequent over the abstract state of the current
module, as in a proof of `prove_temporal_by (abstract)`. -/
def isAbstractSequent : TacticM Bool := withMainContext do
  let target ← Lentil.ProofMode.cleanupAnnotAndMore (← getMainTarget)
  let_expr Lentil.ProofMode.Entails σ _ _ := target | return false
  let .app state fields := σ.consumeMData | return false
  let some stateDecl ← resolveConst? stateName | return false
  let some fieldsDecl ← resolveConst? fieldAbstractDispatcherName | return false
  return state.isAppOf stateDecl && fields.isAppOf fieldsDecl

/-- As in narrowing, unfold a step with `Label.cases` and `NextTr`. Its negation
rules out every action on that step. If this simplifies a premise to `False`, the
remaining premises already imply the step. -/
def elabTemporalClearImpliedNextStep : DesugarTacticM Unit := veilWithMainContext do
  let some nextStep ← resolveConst? assembledNextStepName | return
  for fv in ← findHypsContainingConst nextStep do
    unless (← instantiateMVars (← fv.getType)).consumeMData.isAppOf nextStep do continue
    let some name := (← getLCtx).getRoundtrippingUserName? fv | continue
    let h := mkIdent name
    let check ← `(tactic| have : type_of% $h := by
      clear $h
      by_contra noStep
      simp only [$assembledNextStep:ident, $labelCases:ident, $assembledNextTr:ident,
        _root_.not_or, _root_.not_exists] at noStep
      simp only [noStep, _root_.false_or, _root_.or_false, false_and, and_false, exists_false] at *)
    -- Only the clear belongs in the user's proof and its desugaring.
    if ← withoutModifyingState (m := TacticM) (tryTactic (withoutRecover (evalTactic check))) then
      veilEvalTactic (← `(tactic| try clear $h))

/-- Unfold the module declarations at `State (FieldAbstractType …)`. Ghost functions
can occur both in the property and inside an action exposed by `nextSimp`. -/
def elabTemporalAbstractUnfold : DesugarTacticM Unit := do
  let mod ← getCurrentModule (errMsg := "the abstract temporal route must be used inside a Veil module")
  let ghostFunctions ← resolveIdents <| mod._derivedDefinitions.valuesArray.filterMap fun d =>
    match d.kind with
    | .ghost false | .theoryGhost false => some d.name
    | _ => none
  -- After `enabledSimp`, the enabledness of an action is its `enabled` definition, or
  -- `Transition.enabled` if the action has no `enabled_local_eq`
  let unfolds := (← resolveIdents <|
    #[assembledNextStepName, assembledNextTrName, ``Transition.enabled] ++
      mod.actions.map (fun a => toEnabledName (toExtName a.name))) ++ ghostFunctions
  let caseTypes := #[mkIdent ``Exists, mkIdent ``And] ++ (← resolveIdents #[labelTypeName])
  let reductions := #[mkIdent `nextSimp, mkIdent `substateSimp,
    fieldLabelToCodomain stateName, fieldLabelToDomain stateName] ++ ghostFunctions
  veilEvalTactic (← `(tactic| all_goals (
    (try veil_cases_type* $(mkIdent ``And))
    __veil_temporal_clear_implied_next_step
    veil_simp only [$(mkIdent `enabledSimp):ident, $(mkIdent ``enabled_exists_param):ident] at *
    veil_dsimp only [$[$unfolds:ident],*] at *
    (try veil_cases_type* $[$caseTypes:ident]*) <;> (
      veil_dsimp +$(mkIdent `instances) only [$[$reductions:ident],*] at *
      -- The parameters and choices of the unfolded actions
      (try veil_cases_type* $(mkIdent ``Exists) $(mkIdent ``And))))))

/-! ## Action formulas

The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` can be an action formula, such as the group `up ∨ hop ·`, which is
`Lentil.action_of_pred (⟨ up ⟩ ∨ ⟨ hop · ⟩)`. Before the finite window, `tsimp_action_of_pred` turns a step of
it into the formula over its actions, `⟨ up ⟩ ∨ ⟨ hop · ⟩`, and its enabledness into that of its actions,
`Enabled up ∨ ∃ n, Enabled (hop n)`. In the finite window, a hypothesis then holds a step of one of several
actions, as `up.ext.tr … s s' ∨ ∃ n, hop.ext.tr … n … s s'`. `elabUnveilTemporalSplitSteps` splits the goal
into one goal per action, so that narrowing (`elabLivenessNarrowAction`) sees the step of a single action. -/

/-- Simplify the whole `Enabled a` while the quantifiers for open action parameters are still
inside it. The action's enabledness definition exposes which parameters its guard uses. -/
simproc_decl simplifyEnabledAtom (Lentil.tl_enabled _) := fun e => do
  let_expr Lentil.tl_enabled σ act := e | return .continue
  let mod ← getCurrentModule
  let enabledDefs ← mod.actions.filterMapM fun actDecl =>
    resolveConst? (toEnabledName (toExtName actDecl.name))
  let rules := #[`enabledSimp, ``_root_.exists_const, ``_root_.forall_const,
    ``_root_.not_false_eq_true, ``_root_.and_true, ``_root_.true_and] ++ enabledDefs
  -- Distribute enabledness over groups before rewriting each member with its action-local equation.
  let simplify := (Veil.Simp.simp #[`action_of_pred_simp]).andThen (Veil.Simp.simp rules)
  withLocalDeclD `s σ fun s => do
    let enabled ← mkAppM ``Lentil.enabled #[act, s]
    let result ← simplify enabled
    if result.expr == enabled then return .continue
    -- `tl_enabled act` is `state_pred (enabled act)`. Lift the pointwise equality back to that predicate.
    let predResult ← result.addLambdas #[s]
    let statePred ← mkAppOptM ``Lentil.state_pred #[some σ]
    return .done (← Lean.Meta.Simp.mkCongrArg statePred predResult)

/-- Unfold the temporal definitions of the module (`veil_temporal_def`) in the main goal. One definition can
use another, and `dsimp` unfolds them all. -/
def elabUnveilTemporalDefinitions : DesugarTacticM Unit := veilWithMainContext do
  let mod ← getCurrentModule (errMsg := "unveil_temporal: not inside a Veil module")
  let defs ← mod.temporalDefinitions.filterMapM fun dd => resolveConst? dd.name
  unless ← localContextOrTargetContainsAnyConst defs do return
  let defIds := defs.map mkIdent
  veilEvalTactic (← `(tactic| veil_dsimp only [$[$defIds:ident],*] at *))

/-- Turn the action formulas of the main goal into formulas over their actions (`tsimp_action_of_pred`). -/
def elabUnveilTemporalActionFormulas : DesugarTacticM Unit := veilWithMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if (target.find? (·.isConstOf ``Lentil.action_of_pred)).isSome then
    veilEvalTactic (← `(tactic| tsimp_action_of_pred at *))

/-- An `rcases` pattern that takes a proof of `e` apart along its `∨`, `∃` and `∧`, as far as they contain a
step of one of the transitions `trs`. Each case then has the step of a single action in a hypothesis of its
own. The parts get inaccessible names. -/
private partial def stepCasesPattern (trs : Array Name) (e : Expr) : MetaM (TSyntax `rcasesPat) := do
  let e ← whnfR e
  unless mentionsStepOf trs e do return ← `(rcasesPat| _)
  match_expr e with
  | Or a b => `(rcasesPat| ($(← stepCasesPattern trs a) | $(← stepCasesPattern trs b)))
  | And a b => `(rcasesPat| ⟨$(← stepCasesPattern trs a), $(← stepCasesPattern trs b)⟩)
  | Exists α p => withLocalDeclD `x α fun x => do
    `(rcasesPat| ⟨_, $(← stepCasesPattern trs (mkApp p x).headBeta)⟩)
  | _ => `(rcasesPat| _)

/-- Split the main goal into one goal per action whose step a hypothesis holds, along with the other actions.
For the hypothesis `up.ext.tr … s s' ∨ ∃ n, hop.ext.tr … n … s s'`, the goal becomes one goal with
`up.ext.tr … s s'` and one with `hop.ext.tr … n … s s'` for some `n`. A guard in such a hypothesis, as
`g s ∧ up.ext.tr … s s'`, becomes a hypothesis of its own. Every such hypothesis is split, one at a time. -/
partial def elabUnveilTemporalSplitSteps : DesugarTacticM Unit := do
  let mod ← getCurrentModule (errMsg := "unveil_temporal: not inside a Veil module")
  let trs ← mod.actions.filterMapM fun act => resolveConst? (toTransitionName (toExtName act.name))
  let some (h, pat) ← veilWithMainContext do
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← whnfR (← instantiateMVars ldecl.type)
        unless ty.isAppOf ``Or || ty.isAppOf ``And || ty.isAppOf ``Exists do continue
        unless mentionsStepOf trs ty do continue
        return some (mkIdent ldecl.userName, ← stepCasesPattern trs ty)
      return none
    | return
  veilWithMainContext <| veilEvalTactic (← `(tactic| rcases $h:ident with $pat:rcasesPat))
  discard <| veilOnEachGoal (← getUnsolvedGoals) do
    veilWithMainContext <| veilEvalTactic (← `(tactic| expose_names))
    elabUnveilTemporalSplitSteps

/-! ## Successful action steps via WP -/

/-- Which goals `unveil_temporal_wp` gives the WP of their step, why the others are unveiled by
the relational route, and which `NextStep` premises a step implies. -/
initialize registerTraceClass `veil.unveilTemporalWp

/-- The step relations `a.ext.tr` of the module's actions. With `native := false`, only those of
the actions that are not native `transition`s; these actions have a generated WP. -/
private def actionTransitions (native : Bool) : TacticM (Array Name) := do
  let mod ← getCurrentModule
  mod.actions.filterMapM fun a =>
    if a.info.isTransition && !native then pure none
    else resolveConst? (toTransitionName (toExtName a.name))

/-- The reader, pre-state and post-state of `e`, if `e` is a step of one of `rels`, such as
`a.ext.tr … rd st st'` or `NextStep … rd st st'`. -/
private def stepStates? (rels : Array Name) (e : Expr) : Option (Expr × Expr × Expr) := do
  let some rel := e.getAppFn.constName? | none
  guard (rels.contains rel)
  let args := e.getAppArgs
  guard (args.size ≥ 3)
  return (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)

/-- Before `__veil_temporal_step_wp`: unfold `nextSimp` once in the goal and in every premise
without a step, as `elabUnveilTemporalGoal` does. This unfolds, for example, a ghost relation
or the enabledness of an action. A step stays folded, since `nextSimp` also unfolds the step
relations of the actions. -/
def elabUnveilTemporalWpUnfold : DesugarTacticM Unit := veilWithMainContext do
  let trs ← actionTransitions (native := true)
  let nextStep ← resolveConst? assembledNextStepName
  let mut hyps : Array Ident := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if (← isClass? ty).isSome then continue
    if mentionsStepOf trs ty then continue
    if let some nextStep := nextStep then
      if (ty.find? (·.isConstOf nextStep)).isSome then continue
    let some name := (← getLCtx).getRoundtrippingUserName? d.fvarId | continue
    hyps := hyps.push (mkIdent name)
  veilEvalTactic (← `(tactic| veil_dsimp only [$(mkIdent `nextSimp):ident] at $[$hyps:ident]* ⊢))

/-- After projecting the observed fields of the updated state, simplify the `setSingle`s
that survive. Elaborating a read-after-write law for every field in every branch is costly. -/
private def simplifyStepWpUpdates (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let fields ← IO.mkRef (#[] : Array Name)
  (← instantiateMVars (← g.getType)).forEach fun e => do
    let_expr FieldRepresentation.setSingle _ _ _ inst _ _ _ := e | return
    let .app _ (.const label _) := inst.consumeMData
      | throwError "expected a module field representation in {inst}"
    unless (← fields.get).contains label do fields.modify (·.push label)
  let fields ← fields.get
  if fields.isEmpty then return [g]
  let laws ← fields.mapM fun field =>
    `(($lawfulFieldRepresentation $(mkCIdent field)).$(mkIdent `get_setSingle) (by infer_instance_for_iterated_prod))
  evalTacticAt (← `(tactic| (
    veil_simp +$(mkIdent `instances) only [$[$laws:term],*]
    veil_simp +$(mkIdent `instances) only [$(mkIdent `fieldRepresentationSetSimpPost):ident,
      $(fieldLabelToDomain stateName):ident, $(fieldLabelToCodomain stateName):ident, ite_self]))) g

/-- Why the step `step` from `st` to `dst` cannot take the WP of its action in `g`, or `none` if
it can. The goal must mention the post-state `dst`, and no other premise may: the WP is only of
the goal. In a chain of steps, such as `a.ext.tr … s s'` and `b.ext.tr … s' s''` with a goal
about `s''`, only the last one can. -/
private def stepWpBlocker? (g : MVarId) (step : LocalDecl) (st dst : Expr) :
    MetaM (Option MessageData) := g.withContext do
  unless dst.isFVar && dst != st do
    return some (← addMessageContext m!"the post-state of {step.userName} is no variable")
  unless (← instantiateMVars (← g.getType)).containsFVar dst.fvarId! do
    return some (← addMessageContext
      m!"the goal does not mention the post-state {dst} of {step.userName}")
  let others ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail || d.fvarId == step.fvarId || d.fvarId == dst.fvarId! then return acc
    let mentions := (← instantiateMVars d.type).containsFVar dst.fvarId! ||
      d.value?.any (·.containsFVar dst.fvarId!)
    return if mentions then acc.push d.userName else acc
  if others.isEmpty then return none
  let names := MessageData.joinSep (others.toList.map toMessageData) ", "
  return some (← addMessageContext m!"{if others.size == 1 then "premise" else "premises"} {names} \
    {if others.size == 1 then "mentions" else "mention"} the post-state {dst} of {step.userName}")

/-- The step in `g` that can take the WP (`stepWpBlocker?`), whatever the order of the premises,
or why there is none. `stepRels` are the step relations, `NextStep` included; only the steps of
`wpTrs` have a WP. -/
private def stepForWp? (wpTrs stepRels : Array Name) (g : MVarId) :
    MetaM (Except MessageData LocalDecl) := g.withContext do
  let mut reason : Option MessageData := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, st, dst) := stepStates? stepRels ty | continue
    if let some r ← stepWpBlocker? g d st dst then
      reason := reason <|> some r
      continue
    if (stepStates? wpTrs ty).isSome then return .ok d
    -- The step into the state of the goal has no WP
    let rel := ty.getAppFn.constName!
    let act := rel.getPrefix.getPrefix
    let what := if toTransitionName (toExtName act) == rel then m!"the native transition `{act.getString!}`"
      else m!"`{rel.getString!}`"
    return .error m!"premise {d.userName} is a step of {what}, which has no WP"
  return .error (reason.getD m!"no step of an action")

/-- Given a module action's step that can take the WP (`stepForWp?`), abstract the post-state
out of the goal and pass that predicate to the action's generated WP. The step and the
post-state are then cleared. -/
private def applyStepWp (g : MVarId) (step : LocalDecl) : TacticM (List MVarId) := g.withContext do
  let stepType := (← instantiateMVars step.type).consumeMData
  let actName := stepType.getAppFn.constName!.getPrefix
  let args := stepType.getAppArgs
  let params := args.extract 0 (args.size - 3)
  let #[rd, st, dst] := args.extract params.size args.size | throwError "expected a transition"
  let target ← instantiateMVars (← g.getType)
  let statePred ← mkLambdaFVars #[dst] target
  let post := mkLambda `rd .default (← inferType rd) statePred
  let continuation := mkLambda `ret .default (mkConst ``Unit) post
  let success := mkLambda `ex .default (mkConst ``Int) (mkConst ``True)
  let derived := mkAppN (mkConst (toDerivedEqName actName)) params
  let computed := mkAppN (mkConst (toWpEqName actName)) (params ++ #[success, continuation, rd, st])
  let rule ← mkAppM ``VeilM.post_of_step_wp #[derived, computed, step.toExpr]
  let [wp] ← g.apply rule | throwError "expected the action WP as the only premise"
  let wp ← try (← wp.clear step.fvarId).clear dst.fvarId!
    catch e => throwError "another premise mentions the post-state: {e.toMessageData}"
  let goals ← evalTacticAt (← `(tactic| (
    dsimp only [$(mkIdent (toWpName actName)):ident, $(mkCIdent ``letEq):ident]
    veil_simp +$(mkIdent `instances) only [↓ IsSubStateOf.getFrom_setIn_idempotent, ite_self]
    -- A guard of the action can use a ghost relation, see `elabUnveilTemporalWpUnfold`
    veil_dsimp only [$(mkIdent `nextSimp):ident]))) wp
  return (← goals.mapM simplifyStepWpUpdates).flatten

/-- Give `g` the WP of each of its steps, from the last state back: for `a.ext.tr … s s'` and
`b.ext.tr … s' s''` with a goal about `s''`, first the WP of `b`, then that of `a`. Fails if no
step can take the WP, or if a step is left that cannot (`stepRels` are the step relations,
`NextStep` included), so that no step stays folded in a goal. -/
private partial def applyStepWps (wpTrs stepRels : Array Name) (g : MVarId) (first := true) :
    TacticM (List MVarId) := do
  match ← stepForWp? wpTrs stepRels g with
  | .ok step =>
    let goals ← applyStepWp g step
    return (← goals.mapM (applyStepWps wpTrs stepRels · (first := false))).flatten
  | .error reason =>
    if first then throwError reason
    let left ← g.withContext do (← getLCtx).anyM fun d => do
      if d.isImplementationDetail then return false
      return (stepStates? stepRels (← instantiateMVars d.type).consumeMData).isSome
    if left then throwError "a step is left after the WP of a later one: {reason}"
    return [g]

/-- Before the WP: clear every `NextStep` premise that a step of an action between the same
states implies, since that step is one of the branches of `NextStep`; narrowing
(`elabLivenessNarrowAction`) does the same. Split the first other `NextStep` premise into one goal
per action, with the step of that action, and clear its copies. -/
private def splitNextStep (trs : Array Name) : TacticM Unit := withMainContext do
  let some nextStep ← resolveConst? assembledNextStepName | return
  let premises ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    return acc.push (d, (← instantiateMVars d.type).consumeMData)
  let mut split : Option (LocalDecl × Expr) := none
  for (d, ty) in premises do
    let some states := stepStates? #[nextStep] ty | continue
    if let some (step, _) := premises.find? (stepStates? trs ·.2 == some states) then
      trace[veil.unveilTemporalWp] "cleared {d.userName}: the step {step.userName} implies it"
      replaceMainGoal [← (← getMainGoal).clear d.fvarId]
    else if let some (_, splitTy) := split then
      if ty == splitTy then replaceMainGoal [← (← getMainGoal).clear d.fvarId]
    else
      split := some (d, ty)
  let some (d, _) := split | return
  withMainContext do
    let some name := (← getLCtx).getRoundtrippingUserName? d.fvarId
      | throwError "inaccessible NextStep {d.userName}"
    evalTactic (← `(tactic| (
      obtain ⟨label, step⟩ := $(mkIdent name):ident
      cases label <;> dsimp only [$assembledNextTr:ident] at step <;> expose_names)))

/-- `__veil_temporal_step_wp`: after `splitNextStep`, give each goal the WP of its steps of
actions (`applyStepWps`). A goal that this fails for keeps its steps and is returned, for the
relational route. Fails if no goal gets a WP. -/
private def stepWpCore : TacticM (List MVarId) := focus do
  let wpTrs ← actionTransitions (native := false)
  let trs ← actionTransitions (native := true)
  splitNextStep trs
  let stepRels := trs ++ (← resolveConst? assembledNextStepName).toArray
  let goals ← getUnsolvedGoals
  let mut result : Array MVarId := #[]
  let mut kept : Array MVarId := #[]
  let mut firstError : Option MessageData := none
  for g in goals do
    try
      result := result ++ (← applyStepWps wpTrs stepRels g)
    catch e =>
      -- With a single goal, the message for the whole goal has the reason
      if goals.length > 1 then
        trace[veil.unveilTemporalWp] "relational route for {← g.getTag}: {e.toMessageData}"
      firstError := firstError <|> some e.toMessageData
      result := result.push g
      kept := kept.push g
  if kept.size == goals.length then
    throwError "no goal gets a WP: {firstError.getD m!"no goals"}"
  trace[veil.unveilTemporalWp] "WP for {goals.length - kept.size} of {goals.length} goals"
  setGoals result.toList
  return kept.toList

elab "__veil_temporal_step_wp" : tactic => discard stepWpCore

/-! ## Common pipeline -/

/-- Narrow, concretize, unfold, neutralize and simplify the main goal, one goal of the
    finite window. -/
def elabUnveilTemporalGoal : DesugarTacticM Unit := do
  -- Narrowing
  -- elabLivenessNarrowNext
  elabLivenessNarrowInit
  elabLivenessNarrowAction
  elabLivenessNarrowEnabled
  elabLivenessNarrowAssumptions
  elabLivenessNarrowInvariants
  elabLivenessNarrowLocalRProp
  -- Generalize
  veilWithMainContext do
    veilEvalTactic (← `(tacticSeq|
      __veil_concretize_state_wp
      __veil_concretize_fields_wp_onepass !))
  -- Unfold (finding-based, self-skipping)
  elabLivenessUnfoldAssumptionsCore
  elabLivenessUnfoldInvariantsCore
  veilWithMainContext do
    veilEvalTactic (← `(tacticSeq|
      veil_dsimp only [$(mkIdent `nextSimp):ident, $(fieldLabelToCodomain stateName):ident, $(fieldLabelToDomain stateName):ident] at *
      -- Neutralize
      __veil_neutralize_decidable_inst))
  -- Classical simplification
  veilWithMainContext do
    veilEvalTactic (← elabSimplifyBeforeConcretizeWp (fast := true) (simpHinv := true))

/-- `elabUnveilTemporalGoal` for `unveil_temporal_wp`: narrow the main goal, one goal of the
finite window, and give each step of an action the WP of the action (`__veil_temporal_step_wp`).
A goal that keeps its step is unveiled by `elabUnveilTemporalGoal`. If no goal gets a WP, the
main goal is unveiled by `elabUnveilTemporalGoal` as a whole. -/
def elabUnveilTemporalGoalWp : DesugarTacticM Unit := fun ref => do
  let saved ← ref.get
  let wpRoute : DesugarTacticM Unit := do
    elabLivenessNarrowEnabled
    elabLivenessNarrowAssumptions
    elabLivenessNarrowInvariants
    elabLivenessUnfoldAssumptionsCore
    elabLivenessUnfoldInvariantsCore
    elabUnveilTemporalWpUnfold
    let kept ← stepWpCore
    -- `stepWpCore` is `__veil_temporal_step_wp`, which the desugaring replays
    let stepWp : TSyntax AccumulatedTacticKinds ← `(tactic| __veil_temporal_step_wp)
    modify (·.push stepWp)
    discard <| veilOnEachGoal kept elabUnveilTemporalGoal
  -- As `DesugarTacticM.orElse`, which does not pass the exception on
  try withoutRecover (wpRoute ref)
  catch e =>
    ref.set saved
    trace[veil.unveilTemporalWp] "relational route for the whole goal: {e.toMessageData}"
    elabUnveilTemporalGoal ref

/-- Unveil a temporal proof obligation by narrowing, concretizing, unfolding,
    neutralizing, and simplifying. Finding-based sub-tactics self-skip when
    their targets are not present.

    An action formula, such as the group `up ∨ down` of `𝒲ℱ (up ∨ down)`, is first turned into
    a formula over its actions (`elabUnveilTemporalActionFormulas`).

    `elabUnveilTemporalPreparePremises` splits a conjunction in the finite window into one
    goal per conjunct, and `elabUnveilTemporalSplitSteps` a step of one of several actions into
    one goal per action. Each of these goals is unveiled by itself (`elabUnveilTemporalGoal`),
    in place of the main goal; the other goals are left as they are.

    Over the module's abstract state (`abstract`, see `isAbstractSequent`), the middle
    part is `elabTemporalAbstractUnfold` instead, and every goal of the finite window is
    processed. The `Decidable` instances are not neutralized there, so that lemmas stated
    with the usual instances still apply; `veil_solve_temporal` neutralizes them.

    With `useWp` (`unveil_temporal_wp`), each goal of the finite window is unveiled by
    `elabUnveilTemporalGoalWp`. Over the abstract state, `useWp` changes nothing. -/
def elabUnveilTemporal (abstract : Bool := false) (useWp : Bool := false) : DesugarTacticM Unit := do
  let others := (← getUnsolvedGoals).drop 1
  elabUnveilTemporalDefinitions
  unless abstract do
    -- Temporal atoms can reconstruct `Theory`/`State` when supplying ghost defaults.
    -- Resolve locality from each call before finite-window reduction unfolds its body.
    veilWithMainContext do
      veilEvalTactic (← `(tactic| veil_simp +$(mkIdent `instances) only
        [↓ $(mkIdent ``replaceLocalRPropGeneralCase):ident, $(mkIdent `substateSimp):ident] at *))
    veilWithMainContext do
      if ← localContextOrTargetContainsAnyConst #[``Lentil.tl_enabled] then
        veilEvalTactic (← `(tactic| veil_simp only [↓ $(mkIdent ``simplifyEnabledAtom):ident] at *))
  elabUnveilTemporalActionFormulas
  veilEvalTactic <| ← `(tactic| tsimp only [$(mkIdent ``Lentil.and_imp):ident] ; tfinite_window )
  elabUnveilTemporalPreparePremises
  if abstract then
    elabTemporalAbstractUnfold
    -- Classical simplification
    let simplify ← elabSimplifyBeforeConcretizeWp (fast := true) (simpHinv := true)
    -- As in `__veil_solve_trlo`: `smtSimp` can leave field types as `FieldAbstractType … f`.
    -- The hypotheses from the case splits get names, for the proof to refer to.
    veilEvalTactic (← `(tactic| all_goals (
      ($simplify)
      veil_dsimp +$(mkIdent `instances) only [↓ $(mkIdent `reduceStateLabelDomainCodomainDsimproc):ident] at *
      expose_names)))
  else
    let window := (← getUnsolvedGoals).filter (!others.contains ·)
    let window ← veilOnEachGoal window elabUnveilTemporalSplitSteps
    discard <| veilOnEachGoal window
      (if useWp then elabUnveilTemporalGoalWp else elabUnveilTemporalGoal)

/-- Present equality of Boolean fields propositionally to the SMT Bool embedding.
Leave literal comparisons alone so the rewrite does not recurse on `b = true`. -/
simproc_decl temporalBoolEq (@Eq Bool _ _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  if #[a, b].any (fun x => x.isConstOf ``Bool.true || x.isConstOf ``Bool.false) then
    return .continue
  let iffProof ← mkAppOptM ``Bool.eq_iff_iff #[some a, some b]
  let proof ← mkAppM ``propext #[iffProof]
  return .visit { expr := (← inferType proof).appArg!, proof? := proof }

/-- Solve temporal subgoals by unveiling, normalizing first-order structure, and SMT.
Every goal that unveiling leaves is solved by itself; the other goals are left as they are.
Over the module's abstract state (`abstract`), every goal is solved, after neutralizing
the `Decidable` instances and exposing the fields of the states with their reduced
types. -/
def elabVeilSolveTemporal (abstract : Bool := false) : DesugarTacticM Unit := do
  let others := (← getUnsolvedGoals).drop 1
  elabUnveilTemporal abstract
  -- FOL + SMT
  -- The SMT Bool embedding needs propositional equality under quantifiers;
  -- raw Bool equality can otherwise leave dependent `decide` applications.
  let solve ← `(tacticSeq|
    veil_fol !
    veil_simp only [↓ $(mkIdent ``temporalBoolEq):ident] at *
    veil_solve)
  if abstract then
    -- Destructing every structure would also destruct the `Inhabited` instances, whose
    -- `Nonempty` the solver needs
    let structures ← resolveIdents #[stateName, theoryName]
    veilEvalTactic (← `(tactic| all_goals (
      __veil_neutralize_decidable_inst at *
      veil_destruct only [$[$structures:ident],*]
      ($solve))))
  else
    let unveiled := (← getUnsolvedGoals).filter (!others.contains ·)
    discard <| veilOnEachGoal unveiled (veilWithMainContext <| veilEvalTactic solve)

elab_rules : tactic
  -- | `(tactic| __liveness_drop_init%$tk) => elabLivenessDropInit.runByOption tk
  -- | `(tactic| __liveness_drop_invariants%$tk) => elabLivenessDropInvariants.runByOption tk
  | `(tactic| __liveness_reduce_to_safety%$tk) => elabLivenessReduceToSafety.runByOption tk
  | `(tactic| __liveness_narrow_localrprop%$tk) => elabLivenessNarrowLocalRProp.runByOption tk
  -- | `(tactic| __liveness_narrow_next%$tk) => elabLivenessNarrowNext.runByOption tk
  | `(tactic| __liveness_narrow_enabled%$tk) => elabLivenessNarrowEnabled.runByOption tk
  | `(tactic| __liveness_narrow_invariants%$tk) => elabLivenessNarrowInvariants.runByOption tk
  | `(tactic| __liveness_narrow_assumptions%$tk) => elabLivenessNarrowAssumptions.runByOption tk
  | `(tactic| __liveness_unfold_assumptions_core%$tk) => elabLivenessUnfoldAssumptionsCore.runByOption tk
  | `(tactic| __liveness_unfold_invariants_core%$tk) => elabLivenessUnfoldInvariantsCore.runByOption tk
  | `(tactic| __liveness_narrow_init%$tk) => elabLivenessNarrowInit.runByOption tk
  | `(tactic| __liveness_narrow_action%$tk) => elabLivenessNarrowAction.runByOption tk
  | `(tactic| __unveil_temporal_prepare_premises%$tk) => elabUnveilTemporalPreparePremises.runByOption tk
  | `(tactic| __veil_temporal_clear_implied_next_step%$tk) => elabTemporalClearImpliedNextStep.runByOption tk
  | `(tactic| unveil_temporal_wp%$tk) =>
    (do elabUnveilTemporal (← isAbstractSequent) (useWp := true) : DesugarTacticM Unit).runByOption tk
  | `(tactic| unveil_temporal%$tk) =>
    (do elabUnveilTemporal (← isAbstractSequent) : DesugarTacticM Unit).runByOption tk
  | `(tactic| veil_solve_temporal%$tk) =>
    (do elabVeilSolveTemporal (← isAbstractSequent) : DesugarTacticM Unit).runByOption tk

syntax (name := tlaGroundBigopTac) "tground_bigop" (Lean.Parser.Tactic.location)? : tactic

elab_rules : tactic
  | `(tactic| tground_bigop%$tk $[$pos:location]? ) => do
    let simps := #[``bigwedge_list_cons, ``bigwedge_list_nil,
      ``bigvee_list_cons, ``bigvee_list_nil].map Lean.mkIdent
    let a := veilEvalTactic <| ← `(tacticSeq| tsimp +$(mkIdent `decide) only [$[$simps:ident],* , ↓ $(mkIdent ``reduceIte):ident] $[$pos:location]? ; tnormalize)
    a.runByOption tk

end Veil.Liveness
