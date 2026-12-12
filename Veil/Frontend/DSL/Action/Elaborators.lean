module

public meta import Lean
public meta import Veil.Frontend.DSL.Action.Syntax
public meta import Veil.Frontend.DSL.Action.DoElab
public meta import Veil.Frontend.DSL.Module.Util
public meta import Veil.Frontend.DSL.Util
public meta import Veil.Util.Meta
public meta import Veil.Util.Tactics
public meta import Veil.Util.ReplacingInstances
public meta import Veil.Frontend.DSL.Tactic.Core

public import Veil.Util.Theorems
public import Veil.Frontend.DSL.Action.Semantics.Theorems

public meta section

open Lean Elab Command Term

/-! # Elaborators for Veil actions

  This file contains the elaborators for Veil actions. Every `action`
  declaration in a Veil `module` elaborates into a plethora of
  inter-related Lean definitions. For an action named `act`:

  1. First of all, we have to elaborate the `veil_do` notation of the
  `action`. We elaborate it generic in the mode as `act.do` (see
  `Semantics/Definitions.lean`), and then, based on `act.do`, define:
    - `act` — the `internal` mode of the action, which is what gets
    called by other actions; this has a return value
    - `act.ext` - the `external` mode of the action; always returning
    `Unit` (the environment does not care about the return value)

  2. Then, from `act`/`act.ext`, we derive `act.wp`/`act.ext.wp`, their
  WP parameterised by a set of exceptions IDs `ExId → Prop` which we
  DON'T care about (assertion failures are treated as exceptions, and
  each assertion has its unique ID).
-/

open Loom.Order
open scoped Loom.Order

namespace Veil

theorem contraposition {p q : Prop} (h : ¬q → ¬p) : p → q :=
  fun hp => Classical.byContradiction (fun hnq => h hnq hp)

abbrev FullyQualifiedName := Name
/-- Get the fully qualified name of an _existing_ definition. -/
def getFullyQualifiedName [Monad m] [MonadResolveName m] [MonadEnv m] [MonadOptions m] [MonadLog m] [AddMessageContext m] [MonadError m] (name : Name) : m FullyQualifiedName := do
  resolveGlobalConstNoOverload (mkIdent name)

/-- If `mode?` is `none`, the name is the `.do`-definition of the action, i.e.
the one that is parametric in `mode`. -/
def ProcedureInfo.nameInMode (pi : ProcedureInfo) (mode? : Option Mode) : Name :=
  match mode? with
  | .none => toDoName pi.name
  | .some mode => toActName pi.name mode

/-- `[unchanged|s| id1 id2 ...]` expands to
`id1 = id1s ∧ id2 = id2s ∧ ...`, where `idxs` is the name `idx` with `s` appended. -/
macro_rules
  | `([unchanged|$s:str| $id:ident]) => `($id = $(mkIdent <| id.getId.appendAfter s.getString))
  | `([unchanged|$s| $id $ids*]) => `([unchanged|$s| $id] ∧ [unchanged|$s| $ids*])
  | `([unchanged|$_|]) => `(True)

/-- `[unchanged_fields|s| id1 id2 ...]` does something similar to `unchanged`,
but it also casts the fields to their canonical types using `id`. This is
useful when synthesizing `DecidableEq` instances for fields. -/
elab_rules : term
  | `([unchanged_fields|$s:str| $ids:ident*]) => do
    let mod ← getCurrentModule
    let eqs ← do
      let sigs := mod.signature
      ids.filterMapM fun f => do
        let ty? ← (sigs.find? fun s => s.name == f.getId).mapM (·.typeStx)
        ty?.mapM fun ty => `((@$(mkIdent ``id) $ty $f:ident) = $(mkIdent <| f.getId.appendAfter s.getString))
    let eqConj ← repeatedAnd eqs
    elabTerm eqConj (mkSort .zero)

/-! ## Auxiliary definitions-/
namespace AuxiliaryDefinitions
open Veil Veil.Simp

abbrev Argument := Term
abbrev SyntaxTemplate := Array Argument → TermElabM Term

/-- Template for defining the WP of an action. -/
private def wpTemplate (sourceAction : Name) : SyntaxTemplate :=
  let (handler, post) := (mkVeilImplementationDetailIdent `handler, mkVeilImplementationDetailIdent `post)
  (fun args : Array Term =>
    `(fun $handler $post => [IgnoreEx $handler| $(mkIdent ``wp) (@$(mkIdent sourceAction) $args*) $post]))

/-- Template for defining the transition version of an action, based on its WP. -/
private def transitionTemplate (sourceWpFqn : Name) : SyntaxTemplate :=
  (fun args : Array Term =>
    `($(mkIdent ``VeilSpecM.toTransitionDerived) (@$(mkIdent sourceWpFqn) $args* (fun _ => $(mkIdent ``True)))))

/-- Template for `VeilM.toTransitionDerived` applied to an action. -/
private def derivedTransitionTemplate (sourceAction : Name) : SyntaxTemplate :=
  (fun args : Array Term =>
    `($(mkIdent ``VeilM.toTransitionDerived) (@$(mkIdent sourceAction) $args*)))

/-- Elaborate `simp` theorems that are given as `term`s and add them
into `ctx`, assuming all those `simp` theorems are `pre` and `→`. -/
private def elabSimpArgForTerms (ctx : Meta.Simp.Context) (simps : Array (TSyntax `term × Name)) : TermElabM Meta.Simp.Context := do
  -- the following manipulation is adapted from `elabSimpArgs` in `Lean/Elab/Tactic/Simp.lean`
  let indexConfig := ctx.indexConfig
  let simpThms ← simps.filterMapM fun (stx, name) =>
    elabSimpTheoremFromTerm indexConfig (.stx name stx) stx (post := false) (inv := false)
  let mut thmsArray := ctx.simpTheorems
  let mut thms      := thmsArray[0]!
  for entries in simpThms do
    for entry in entries do
      thms := thms.addSimpEntry entry
  let ctx' := ctx.setSimpTheorems (thmsArray.set! 0 thms)
  return ctx'

/-- Perform simplification using `get_setSingle`. This requires
some special handling since these `simp` theorems might only be given
in terms of `Expr`s. -/
private def simpGetSetForFieldRepTC (ctx : Meta.Simp.Context) : TermElabM Meta.Simp.Context := do
  let lctx ← getLCtx
  -- find the local `FieldRepresentation` hypothesis
  let some hyp := lctx.findDecl? (fun decl =>
    if decl.type.getForallBody.getAppFn.constName? == Option.some ``FieldRepresentation
    then .some decl else .none) | return ctx
  -- find the local `LawfulFieldRepresentation` hypothesis, record its name
  let some lawfulRep := lctx.findDecl? (fun decl =>
    if decl.type.getForallBody.getAppFn.constName? == Option.some ``LawfulFieldRepresentation
    then .some (mkIdent decl.userName) else .none) | return ctx
  -- get the state label type name
  let .forallE _ dom _ _ := hyp.type | return ctx
  let some labelTypeName := dom.constName? | return ctx
  -- get the state name from the hypothesis by taking the prefix of the state label type name
  let stateTypeName := labelTypeName.getPrefix
  let fields ← getFieldIdentsForStruct stateTypeName
  let simps ← fields.mapM fun f => do
    let stx ← `(($lawfulRep .$f).$(mkIdent `get_setSingle) (by infer_instance_for_iterated_prod))
    let name ← mkFreshUserName (f.getId ++ `get_setSingle)
    pure (stx, name)
  elabSimpArgForTerms ctx simps

private def simplifierGetSetForFieldRepTC : TermElabM Simplifier := do
  let ctx ← mkVeilSimpCtx #[]
  let ctx' ← simpGetSetForFieldRepTC ctx
  return (evalOpenClassical ∘ Simp.simpCore ctx')

/-- Return all declaration binders/arguments, together with the half-open range
in the corresponding `elabBinders` fvars that belongs to generated extra
parameters. -/
private def declarationAllBindersArgsWithExtraRange (mod : Module) (nm : Name) (dk : DeclarationKind) :
    TermElabM (Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Array Term × Nat × Nat) := do
  let (baseParams, extraParams, actualParams) ← mod.declarationSplitParams nm dk
  let allParams := baseParams ++ extraParams ++ actualParams
  let allBinders ← allParams.mapM (·.binder)
  let allArgs ← allParams.mapM (·.arg)
  pure (allBinders, allArgs, baseParams.size, baseParams.size + extraParams.size)

/-- Define a theorem stating `∀ xs, lhs = rhs xs`, where `proof` is the proof
term for `lhs = rhs xs` (`xs` are free variables in the local context), and
`rhs` is a `Name` (i.e., a definition). `eqThmName` is the name of the theorem
to be defined.

**NOTE**: `extraFVars` will be turned into implicit arguments. -/
private def proveEqAboutBody (lhs : Expr) (rhs : Name) (xs : Array Expr) (proof : Expr)
  (eqThmName : Name) (eqThmAttrs : Array Attribute) (extraFVars : Array Expr := #[]) : TermElabM Unit := do
  let rhs ← Meta.mkAppOptM rhs $ xs.map Option.some
  let eqStatement ← Meta.mkEq lhs rhs
  let (eqStatement, eqProof) ← Meta.withImplicitBinderInfos extraFVars do
    let eqStatement ← instantiateMVars $ ← Meta.mkForallFVars xs eqStatement
    let eqProof ← instantiateMVars $ ← Meta.mkLambdaFVars xs proof
    pure (eqStatement, eqProof)
  let _ ← addVeilTheorem eqThmName eqStatement eqProof (attr := eqThmAttrs)

-- FIXME: Unfolding ghost relation as below is not very good. We might want
-- a new design of `LocalRProp` and have some meta theory over it to avoid
-- such unfolding.
open Meta in
/-- Generate a theorem `wp_local_eq` that rewrites the raw `wp` body to a
simplified form with `LocalRProp.core` in the postcondition and substate/field-
representation machinery largely eliminated.

General idea: consider `act.ext.wp`.
- Step 1: show that
  ```
  act.ext.wp (ρ := ρ) (σ := σ) post r s ↔
  act.ext.wp (ρ := Theory) (σ := State χ) (fun u _ st => post u r (setIn st s)) (readFrom r) (getFrom s)
  ```
  By unfolding and simplifying the *latter* and see if after simplification it `isDefEq`
  *(modulo decidable instances)* to the former. Note that the latter needs simplification
  because the `getFrom` and `setIn` might bring back some already simplified things
  in `act.ext.wp`. For example, consider `act.ext.wp post r s = post r s`. Then
  the latter reduces to `post r (setIn (getFrom s) s)`, which is not definitionally equal
  to the former, but after simplification it is.
- Step 2: changing the `(fun u _ st => post u r (setIn st s))` into
  ```
  fun u _ st => Theory.casesOn (readFrom r) <|
    State.casesOn (getFrom st) fun ... =>
    let ... := (χ_rep _).get ...
    LocalRProp.core u ... ...
  ```
  by using `LocalRProp.core_eq` and `substateSimp`. This step does not require unfolding
  `act.ext.wp`.
- Step 3: show that
  ```
  act.ext.wp (ρ := Theory) (σ := State χ) (fun u _ st => ... LocalRProp.core ...) (readFrom r) (getFrom s) ↔
  act.ext.wp (ρ := Theory) (σ := State FieldAbstractType)
    (fun u _ st => ... LocalRProp.core ...)   -- without (χ_rep _).get let-bindings
    (readFrom r)
    (State.casesOn (getFrom s) fun ... =>
      let ... := (χ_rep _).get ...
      (⟨...⟩ : State FieldAbstractType))
  ```
  by doing `dsimp -zeta [instIsSubStateOfRefl, ...]` + `simp [get_setSingle]`
  on the *former* expression. Currently it also unfolds ghost relations since the content
  of ghost relations also need simplification.

Special note: this simplification also incorporates a lightweight `Decidable` neutralization
step. It's required since the `Decidable` instance arguments will not have matching
types after specializing `ρ`/`σ` to other types. (E.g., a `Decidable` instance argument
for the original `wp` can have type `(s : σ) → ...`, but after specialization it cannot
be an argument of the new `wp`.) This issue might be resolved from a different angle by
doing certain generalization step when generating the `Decidable` instances, but that's
more complicated. Here we are only transforming a fully applied `wp` into a "downstream"
`Prop` for verification, so whether the `Decidable` instances are computational should
not matter much.

Special note: for transition-generated WPs, we skip Step 3 since they are typically in
the shape of `∀ (s : State χ), ...`, for which proving `↔` might be impossible.
-/
private def defineWpLocalEq (mod : Module) (nm : Name) (originalWpApp wpAppAfterSimp : Expr)
    (vs extraFVars : Array Expr) (handler post : Expr)
    (dk : DeclarationKind) (wpDef_fqn : Name) (notFromTransition? : Bool) : TermElabM Unit := do
  -- NOTE: Transition-generated WPs are typically in the shape of `∀ (s : State χ), ...`,
  -- for which proving `↔` in step 3 might be impossible, and consequently, the tactic workflow
  -- needs to be different based on whether step 3 is done. This makes things
  -- complicated, so we just skip the whole `wp_local_eq` generation for transition-generated WPs.
  unless notFromTransition? do
    return

  -- `defineWp` registers the pointwise equality before calling this function.
  let wpEq_fqn ← resolveGlobalConstNoOverloadCore (toWpEqName nm)

  -- FIXME: this way of obtaining the arguments required by `LocalRPropTC` is hacky
  let vs' := vs.take mod.parameters.size
  let localRPropTCArgName := mkVeilImplementationDetailName `localRPropTC
  let localRPropTCArgIdent := mkIdent localRPropTCArgName
  let localRPropTCFqn ← resolveGlobalConstNoOverloadCore localRPropTCName
  -- `post : RProp Unit ρ σ`; apply to `()` to get `SProp ρ σ` for the new `LocalRProp` typeclass
  let localRPropTCArg ← mkAppOptM localRPropTCFqn
    (vs'.map Option.some |>.push (some (mkSort .zero)) |>.push (some (mkApp post (mkConst ``Unit.unit))))
  withLocalDecl localRPropTCArgName BinderInfo.instImplicit localRPropTCArg fun inst => do
    -- Further telescope into r : ρ and s : σ
    let originalWpApp ← etaExpand originalWpApp
    lambdaTelescope originalWpApp fun rs originalWpAppBody => do
      if rs.size != 2 then
        throwError "defineWpLocalEq: expected body to have exactly 2 lambda binders (r, s), got {rs.size}"
      let (r, s) := (rs[0]!, rs[1]!)

      -- Get params
      let (baseParams, extraParams, actualParams) ← mod.declarationSplitParams nm dk
      let allParams := baseParams ++ extraParams ++ actualParams
      let readFromArg ← mkAppM ``readFrom #[r]
      let getFromArg ← mkAppM ``getFrom #[s]
      let theoryType ← (inferType readFromArg >>= instantiateMVars)
      let stateType ← (inferType getFromArg >>= instantiateMVars)

      let uName := mkVeilImplementationDetailName `u
      let thName := mkVeilImplementationDetailName `th
      let stName := mkVeilImplementationDetailName `st
      let uIdent := mkIdent uName
      let thIdent := mkIdent thName
      let stIdent := mkIdent stName

      -- ===== Step 1 (generalize state) =====
      let (curTarget, proof) ← generalizeState
        allParams readFromArg getFromArg theoryType stateType
        uName thName stName handler post r s wpDef_fqn wpAppAfterSimp vs

      -- ===== Step 2 (LocalRProp): apply core_eq + substateSimp =====
      let (curTarget, proof) ← applyLocalRProp curTarget proof nm

      -- ===== Step 3 (eliminate field rep) =====
      let (curTarget, proof) ←
        eliminateFieldRep curTarget proof nm
          allParams theoryType stateType
          uIdent thIdent stIdent localRPropTCArgIdent
          readFromArg getFromArg handler wpDef_fqn vs extraFVars

      -- Register theorem: ∀ (vs handler post inst r s), rawBody = curResult.expr
      let fvars := (vs ++ #[handler, post, inst, r, s])
      let (eqStatement, eqProof) ← Meta.withImplicitBinderInfos extraFVars do
        let eqStatement ← instantiateMVars $ ← mkForallFVars fvars (← mkEq originalWpAppBody curTarget)
        let eqProof ← do
          -- Reuse the named equality instead of embedding its simplifier proof again.
          let pfPre ← mkAppOptM wpEq_fqn ((vs ++ #[handler, post, r, s]).map some)
          let pf ← mkEqTrans pfPre proof
          instantiateMVars $ ← mkLambdaFVars fvars pf
        pure (eqStatement, eqProof)
      trace[veil.debug] "final eq statement: {eqStatement}"
      let _ ← do
        addVeilTheorem (toWpLocalEqName nm) eqStatement eqProof
where
  /-- Simplify using the locally assumed `LocalRProp` instance for `post` *only*. -/
  buildLocalRPropSimp : TermElabM Simplifier := do
    let ctx ← mkVeilSimpCtx #[]
    let simpTerm ← `(term| $(mkIdent `LocalRProp.core_eq) ($(mkIdent `self) := by assumption))
    let arr := #[(simpTerm, (← mkFreshUserName `LocalRProp.core_eq))]
    let ctx' ← elabSimpArgForTerms ctx arr
    pure <| Simp.simpCore ctx'
  /-- Step 1: Construct the wp specialized to `(Theory, State χ)` with reflexive
  substate instances, adjusted post (`fun u _ st => post u r (setIn st s)`),
  and `readFrom r`/`getFrom s`. -/
  generalizeState (allParams : Array Parameter)
      (readFromArg getFromArg theoryType stateType : Expr)
      (uName thName stName : Name)
      (handler post r s : Expr) (wpDef_fqn : Name)
      (wpAppAfterSimp : Expr) (vs : Array Expr)
      : TermElabM (Expr × Expr) := do
    let step1AllArgs ← specializeArgsForStateχ allParams vs theoryType stateType
    let step1Post ← withLocalDeclsDND #[(uName, mkConst ``Unit), (thName, theoryType), (stName, stateType)] fun arr => do
      let setInSt ← mkAppM ``setIn #[arr[2]!, s]
      mkLambdaFVars arr (mkAppN post #[arr[0]!, r, setInSt])
    let step1Target ← Tactic.classical <|
      mkAppOptM wpDef_fqn <| step1AllArgs ++ #[some handler, some step1Post, some readFromArg, some getFromArg]
    trace[veil.debug] "step 1 target: {step1Target}"
    let step1Simp := (Simp.unfold #[wpDef_fqn] |>.andThen (evalOpenClassical ∘ Simp.simp #[`substateSimp]))
    let step1Result ← step1Simp step1Target
    let source := mkAppN wpAppAfterSimp #[r, s]
    let some decidableNeutralizationPf ← isDefEqModuloDecidableInstances source step1Result.expr
      | throwError m!"wp_local_eq step 1 (generalize state) failed, not definitionally equal\n  source: {source}\n  step1Result: {step1Result.expr}"
    -- Goal: `source = step1Target`
    let proof ← do
      -- `pf1 : step1Target = step1Result.expr`
      let pf1 ← step1Result.getProof
      -- `pf1Symm : step1Result.expr = step1Target`
      let pf1Symm ← mkEqSymm pf1
      match decidableNeutralizationPf with
      | none => pure pf1Symm
      | some pf2 => do
        -- `pf2 : source = step1Result.expr`
        mkEqTrans pf2 pf1Symm
    return (step1Target, proof)
  /-- Step 2: Apply `LocalRProp.core_eq` + `substateSimp` to replace the
  postcondition with `inst.core`. -/
  applyLocalRProp (source proof : Expr) (nm : Name) : TermElabM (Expr × Expr) := do
    let step2Simp ← do
      let localRPropSimp ← buildLocalRPropSimp
      pure <| localRPropSimp |>.andThen (evalOpenClassical ∘ Simp.simp #[`substateSimp])
    let step2Result ← step2Simp source
    if step2Result.expr == source then
      throwError s!"wp_local_eq step 2 (LocalRProp) had no effect for {nm}"
    let proof ← mkEqTrans proof (← step2Result.getProof)
    return (step2Result.expr, proof)
  step3PostTerm (uIdent thIdent stIdent localRPropTCArgIdent : Ident) (abstractStateSortTerm : Term) : TermElabM Term := do
    let step3PostBody ← mod.withTheoryAndStateTermTemplate
      [(.theory, thIdent, false), (.state .none .none, stIdent, false)]
      (some (← `(Prop)))
      (fun theoryFields stateFields => do
        pure <| Syntax.mkApp (← `($localRPropTCArgIdent.$(mkIdent `core))) (theoryFields ++ stateFields))
      (stateSortTerm := some abstractStateSortTerm)
      (stateView := .abstract)
    `(fun $uIdent $thIdent $stIdent => $step3PostBody)
  /-- Step 3: Construct the target at abstract field types using
  `withTheoryAndStateTermTemplate`, then prove equality by simplifying
  the Step 2 result with `dsimp -zeta` + `get_setSingle`.

  The final target is not left as the raw abstract `act.ext.wp`.  We define
  `act.ext.wp_local_eq.pred`, the stable simplified abstract WP predicate, and
  return the corresponding application.  The proof stored in `wp_local_eq`
  itself is the only equality proof connecting the raw WP to this predicate. -/
  eliminateFieldRep (source proof : Expr) (nm : Name)
      (allParams : Array Parameter)
      (theoryType stateType : Expr)
      (uIdent thIdent stIdent : Ident)
      (localRPropTCArgIdent : Ident)
      (readFromArg getFromArg : Expr)
      (handler : Expr) (wpDef_fqn : Name) (vs extraFVars : Array Expr)
      : TermElabM (Expr × Expr) := do
    let (abstractStateSortTerm, abstractStateSortExpr, abstractStateTypeExpr) ← mod.getAbstractStateRelated stateType
    -- (a) Abstract post: fun u th st => Theory.casesOn th ... => State.casesOn st ... => inst.core ...
    let step3Post ← do
      let step3PostTerm ← step3PostTerm uIdent thIdent stIdent localRPropTCArgIdent abstractStateSortTerm
      let step3PostTypeExpr ← mkArrowN #[mkConst ``Unit, theoryType, abstractStateTypeExpr] (Expr.sort 0)
      withoutErrToSorry $ elabTermAndSynthesize step3PostTerm (some step3PostTypeExpr)
    -- (b) Abstract pre-state: State.casesOn (getFrom s) fun f_conc... => let f := (χ_rep _).get f_conc; ...; ⟨f...⟩
    let step3PreState ← do
      let funExpr ← mod.toAbstractStateFun abstractStateSortTerm stateType abstractStateTypeExpr
      Core.betaReduce <| mkApp funExpr getFromArg
    -- (c) Build wp application with abstract types
    let step3AllArgs ← specializeArgsForStateAbstract allParams vs theoryType abstractStateTypeExpr abstractStateSortExpr
    let step3Target ← Tactic.classical <|
      mkAppOptM wpDef_fqn <| step3AllArgs ++ #[some handler, some step3Post, some readFromArg, some step3PreState]
    trace[veil.debug] "step 3 target: {step3Target}"
    -- (d) Prove source = step3Target by simplifying source
    let step3Simp ← do
      let dsimpSubstate : Simplifier :=
        Simp.dsimp #[``instIsSubStateOfRefl, ``instIsSubReaderOfRefl, ``id, `ghostRelSimp] { zeta := false, instances := true }    -- note the ``ghostRelSimp` here
      let getSetSimp ← simplifierGetSetForFieldRepTC
      -- let localRPropSimp : Simplifier := (evalOpenClassical ∘ (Simp.simp #[`LocalRProp.core_eq]))
      pure <| Simp.unfold #[wpDef_fqn] |>.andThen dsimpSubstate
        -- |>.andThen localRPropSimp
        |>.andThen (evalOpenClassical ∘ getSetSimp)
    let step3SimpResult ← step3Simp source
    -- unless ← isDefEq step3SimpResult.expr step3Target do
    let some decidableNeutralizationPf ← isDefEqModuloDecidableInstances step3SimpResult.expr step3Target
      | throwError m!"wp_local_eq step 3 (eliminate field rep) failed for {nm}\n  step3SimpResult: {step3SimpResult.expr}\n  step3Target: {step3Target}"
    let subproof ← do
      -- `pf1 : source = step3SimpResult.expr`
      let pf1 ← step3SimpResult.getProof
      match decidableNeutralizationPf with
      | none => pure pf1
      | some pf2 => do
        -- `pf2 : step3SimpResult.expr = step3Target`
        mkEqTrans pf1 pf2
    let proof ← mkEqTrans proof subproof

    -- Build a generic version of the abstract WP target and simplify it once.
    -- `step3Target` above is the specialization of this generic expression to
    -- the concrete `handler`, `LocalRProp.core` postcondition, `readFrom r`,
    -- and abstracted `getFrom s`.
    let postTy ← mkArrowN #[mkConst ``Unit, theoryType, abstractStateTypeExpr] (mkSort .zero)
    let pName := mkVeilImplementationDetailName `post
    let thName := mkVeilImplementationDetailName `th
    let stName := mkVeilImplementationDetailName `st
    withLocalDeclsDND #[(pName, postTy), (thName, theoryType), (stName, abstractStateTypeExpr)] fun xs => do
      let genericTarget ← Tactic.classical <|
        mkAppOptM wpDef_fqn <| step3AllArgs ++ #[some handler] ++ xs.map some
      let finalSimpBase : Simplifier :=
        Simp.unfold #[wpDef_fqn]
          -- `instances := true` makes `dsimp` visit instance arguments, so the
          -- `nextSimp` entries for `instIsSubStateOfRefl`/`instIsSubReaderOfRefl`
          -- apply: the abstract state and theory are the environment ones, so
          -- `getFrom`/`setIn`/`readFrom` are the identity and are reduced away
          -- instead of being carried into the predicate, where they would block
          -- the projections of the state literals.
          |>.andThen (Simp.dsimp #[`nextSimp] { instances := true })
          |>.andThen (evalOpenClassical ∘ Simp.simp #[`invSimp, `smtSimp])
      let finalSimp : Simplifier :=
        if veil.experimental.wpCompact.get (← getOptions) then
          -- First compact duplicated postcondition branches while preserving
          -- `letEq` sharing barriers; then expose abstract-state conditionals
          -- field-wise without re-running the ITE compactifier.  The field-wise
          -- conditionals of the fields a branch leaves unchanged have identical
          -- branches; `ite_self` collapses them.
          finalSimpBase
            |>.andThen (evalOpenClassical ∘ Simp.simp #[`wpCompactIteSimp])
            |>.andThen (evalOpenClassical ∘ Simp.simp #[`wpCompactStateSimp])
            |>.andThen (Simp.simp #[``ite_self])
            |>.andThen (Simp.simp #[``Veil.Util.neutralizeDecidableInstWithExpectedType])
        else
          finalSimpBase
            |>.andThen (Simp.simp #[``Veil.Util.neutralizeDecidableInstWithExpectedType])
      let genericResult ← finalSimp genericTarget
      let predArgs ← filterArgsByParams allParams vs fun p v => do
        pure <| !(isAbstractStateLocalParam p) && !(← isDecidableDefParameter p v)
      -- The saved local predicate is already specialized to the abstract
      -- theory/state world.  Do not quantify over concrete plumbing parameters
      -- such as `ρ`, `σ`, `χ`, substate/subreader instances, or field
      -- representation instances.  Decidable extra parameters are also
      -- dropped because their propositions may still mention the concrete
      -- field-representation variables; the neutralized simplified body should
      -- not retain them as predicate arguments.
      -- NOTE: I have no idea why there can be mvars, but anyway ...
      let predExpr ← mkLambdaFVars (predArgs ++ #[handler] ++ xs) genericResult.expr >>= instantiateMVars
      /-
      trace[veil.debug] "defining local predicate {toWpLocalPredName nm} with body {predExpr}"
      if predExpr.hasFVar then
        let fvars := collectFVars {} predExpr
        throwError m!"predExpr has unexpected free variables: {← fvars.fvarSet.toList.mapM (·.getUserName)}"
      -/
      let predFqn ← addVeilDefinition (toWpLocalPredName nm) predExpr (attr := #[{name := `reducible}])
      let predAppGeneric ← mkAppOptM predFqn (predArgs.map some ++ #[some handler] ++ xs.map some)
      -- Store the abstract-state simplification proof as a named theorem.
      -- `wp_local_eq` and transition abstraction both need this equality; using
      -- the theorem keeps the generated proof terms from duplicating the full
      -- simplifier proof.
      let localEqBaseArgs := predArgs ++ #[handler] ++ xs
      let localEqBaseArgIds := FVarIdSet.ofArray <| localEqBaseArgs.map (·.fvarId!)
      let genericTargetFVarIds := (collectFVars {} genericTarget).fvarIds
      let localEqExtraArgs := genericTargetFVarIds.filterMap fun id =>
        if localEqBaseArgIds.contains id then none else some (mkFVar id)
      -- WORKAROUND: `genericTarget` is elaborated in a context where some
      -- outer generated `Decidable` instances may survive as free variables
      -- even after `Tactic.classical`.  The intended `.wp_eq.local` theorem is
      -- currently used only by transition weakening rewrites, so keep `.pred`'s
      -- interface clean and quantify these leftover variables only on the
      -- equality theorem.  This relies on the current invariant that
      -- `step3AllArgs` has already specialized away concrete field
      -- representation plumbing, so the extra free variables here should just
      -- be directly retained generated `Decidable` instance variables.
      let localEqArgs := localEqBaseArgs ++ localEqExtraArgs
      let (localEqStatement, localEqProof) ← Meta.withImplicitBinderInfos extraFVars do
        let localEqStatement ← mkForallFVars localEqArgs (← mkEq genericTarget predAppGeneric) >>= instantiateMVars
        let localEqProof ← mkLambdaFVars localEqArgs (← genericResult.getProof) >>= instantiateMVars
        pure (localEqStatement, localEqProof)
      /-
      trace[veil.debug] "defining local equality theorem {toWpLocalEqName nm} with statement {localEqStatement} and proof {localEqProof}"
      if localEqStatement.hasFVar then
        let fvars := collectFVars {} localEqStatement
        throwError m!"wp_local_eq step 3 (eliminate field rep) failed for {nm} because the local equality localEqStatement has unexpected free variables: {← fvars.fvarSet.toList.mapM (·.getUserName)}"
      if localEqProof.hasFVar then
        let fvars := collectFVars {} localEqProof
        throwError m!"wp_local_eq step 3 (eliminate field rep) failed for {nm} because the local equality proof has unexpected free variables: {← fvars.fvarSet.toList.mapM (·.getUserName)}"
      -/
      let localEqFqn ← addVeilTheorem (toWpEqLocalName nm) localEqStatement localEqProof
      let predApp ← mkAppOptM predFqn (predArgs.map some ++
        #[some handler, some step3Post, some readFromArg, some step3PreState])
      -- Connect Step 3 to the saved predicate through the named theorem, not by
      -- inlining the raw `genericResult` proof.
      let localEqProof ← mkAppOptM localEqFqn (predArgs.map some ++
        #[some handler, some step3Post, some readFromArg, some step3PreState] ++
        localEqExtraArgs.map some)
      let proof ← mkEqTrans proof localEqProof
      return (predApp, proof)

/-- **Pre-compute** the `wp` for the given action, store it in the `act.wp`
definition, and prove the pointwise equality `act.wp_eq`.

We can then rewrite/simp using `act.wp_eq` to not have to recompute the WP
for every VC. This is an optimisation — Veil would work without it, but it
would be significantly slower. -/
private def defineWp (mod : Module) (nm : Name) (mode : Mode) (dk : DeclarationKind) (notFromTransition? : Bool) : TermElabM Unit := do
  let modeStr := match mode with | .internal => "internal" | .external => "external"
  -- Use dynamic trace class name so each WP computation appears separately in the profiler
  withTraceNode (`veil.perf.extract.defineWp ++ nm) (fun _ => return s!"defineWp {nm} ({modeStr})") do
    let fqn ← getFullyQualifiedName nm
    let (allBinders, allArgs, extraStart, extraStop) ← declarationAllBindersArgsWithExtraRange mod nm dk
    let wpDef ← wpTemplate fqn allArgs
    elabBinders allBinders $ fun vs => do -- `vs` are the fvars for the definition binders
    let extraFVars := vs.extract extraStart extraStop
    -- Warning to future maintainers: this code performs nitty-gritty simplification,
    -- and we've spent a long time on it. It appears that it's difficult to do this
    -- any other way. Trying to significantly rewrite this code is likely going to
    -- take more time than you'd like or expect.
    -- (1) Elaborate the template for the WP definition, parametrised by
    -- `handler` and `post`
    let e ← withTraceNode (`veil.perf.extract.elabTerm ++ nm) (fun _ => return s!"elabTerm wp {nm}") do
      withoutErrToSorry $ elabTermAndSynthesize wpDef none
    trace[veil.debug] "[{decl_name%}] e: {e}"
    -- (2) Simplify the _body_ of the WP definition and return the simplified
    -- body _and_ the simplified full expression (with lambdas). See note (*)
    -- for why we simplify the body rather than the full expression directly.
    Meta.lambdaTelescope e fun xs body => do -- `xs` are `handler` and `post`, respectively
    let bodyEta ← Meta.etaExpand body
    Meta.lambdaTelescope bodyEta fun rs pointBody => do
      unless rs.size == 2 do
        throwError "defineWp: expected the WP body to accept reader and state arguments, got {rs.size} arguments"
      -- Simplify only after applying the WP predicate to reader and state.
      -- Keeping recursive `wp` occurrences fully applied prevents simp proofs
      -- from acquiring expensive eta junctions between equality steps.
      let mainSimp ← do
        let tmp : Simplifier := @id Simplifier (evalOpenClassical ∘ Simp.simp #[`wpSimp])
          |>.andThen (evalOpenClassical ∘ Simp.simp #[`forallQuantifierSimp])
          |>.andThen (evalOpenClassical ∘ Simp.simp #[`substateSimp])
        let ss ← simplifierGetSetForFieldRepTC
        -- (1) simplify using `get_setSingle`
        pure <| (tmp |>.andThen ss
          -- (2) simplify the resulting things
          |>.andThen (evalOpenClassical ∘ Simp.simp
            #[fieldLabelToDomainName stateName,
              fieldLabelToCodomainName stateName,
              `fieldRepresentationSetSimpPost]))
      let simp := (Simp.unfold #[fqn]) |>.andThen mainSimp
      let resPoint ← withTraceNode (`veil.perf.extract.wpSimp ++ nm) (fun _ => return s!"wpSimp {nm}") do
        withBackwardsCompatibility <| simp pointBody
      let simplifiedBody ← Meta.mkLambdaFVars rs resPoint.expr
      -- (3) Construct the expression for `act.wp`
      -- The expression for `act.wp`; **TODO** register as a derived definition
      let wpExpr ← instantiateMVars $ ← Meta.mkLambdaFVars (vs ++ xs) simplifiedBody
      let wpSimpAttrLow ← elabAttr $ ← `(Parser.Term.attrInstance| wpSimp ↓ low)
      let wpDef_fqn ← addVeilDefinition (toWpName nm) wpExpr (attr := #[{name := `reducible}, wpSimpAttrLow])
      -- We want to prove the pointwise equality:
      -- `∀ handler post r s, wp (@sourceAction args*) post r s =
      --   @wpDefName args* handler post r s`
      -- But elaborating this here is cumbersome, since we would need a type
      -- annotation for the return type of the action, as well as typeclass
      -- instances. So instead of constructing this equality at the syntax level,
      -- we construct it directly as an `Expr`.
      -- (*) it's easier to construct the proof here with the body
      let #[handler, post] := xs | throwError "defineWp: expected 2 arguments, got {xs.size}"
      let wpSimpAttrHigh ← elabAttr $ ← `(Parser.Term.attrInstance| wpSimp ↓ high)
      proveEqAboutBody pointBody wpDef_fqn (vs ++ xs ++ rs) (← resPoint.getProof) (toWpEqName nm) #[wpSimpAttrHigh]
        (extraFVars := extraFVars)

      if mod._useLocalRPropTC then
      if dk matches .derivedDefinition .actionLike _ then
      if mode matches .external then
        try
          defineWpLocalEq mod nm body simplifiedBody vs extraFVars handler post dk wpDef_fqn notFromTransition?
        catch ex =>
          -- For non-transition wps, warn if any step fails (all 3 steps expected)
          logWarning m!"unable to generate wp_local_eq for {nm}: {ex.toMessageData}"

/-- The template for proving `derive_eq` theorems for transitions. -/
theorem derive_eq_template {act : VeilM m ρ σ α}
  {spec : (Int → Prop) → VeilSpecM ρ σ α}
  {tr : Transition ρ σ}
  (heq1 : ∀ (handler : Int → Prop) (post : RProp α ρ σ) (r : ρ) (s : σ),
    [IgnoreEx handler| wp act post r s] = spec handler post r s)
  (heq2 : VeilSpecM.toTransitionDerived (spec fun _ => True) = tr) :
  act.toTransitionDerived = tr :=
  Eq.trans (congrArg VeilSpecM.toTransitionDerived (by
    funext post r s
    exact heq1 (fun _ => True) post r s)) heq2

/-- Pre-compute the transition for the given action, store it in the `act.ext.tr`
definition, and prove `act.ext.tr_eq` which states that this definition is equal to
`VeilSpecM.toTransitionDerived (wp act.post)`. -/
private def defineTransition (mod : Module) (nm : Name) (dk : DeclarationKind) : TermElabM Unit := do
  -- Use dynamic trace class name so each transition computation appears separately in the profiler
  withTraceNode (`veil.perf.extract.defineTransition ++ nm) (fun _ => return s!"defineTransition {nm}") do
    let sourceWpFqn ← getFullyQualifiedName (toWpName nm)
    let (allBinders, allArgs, extraStart, extraStop) ← declarationAllBindersArgsWithExtraRange mod nm dk
    let trDef ← transitionTemplate sourceWpFqn allArgs
    elabBinders allBinders $ fun vs => do
      let extraFVars := vs.extract extraStart extraStop
      -- (1) Elaborate the template
      let e ← withTraceNode (`veil.perf.extract.elabTerm ++ nm) (fun _ => return s!"elabTerm transition {nm}") do
        withoutErrToSorry $ elabTermAndSynthesize trDef none
      trace[veil.debug] "[{decl_name%}] e: {e}"
      -- (2) Simplify
      Meta.lambdaTelescope e fun xs body => do
        let simp := Simp.dsimp #[``VeilSpecM.toTransitionDerived, ``Loom.Cont.inv, ``Loom.Order.compl] { unfoldPartialApp := true : Meta.Simp.Config }
          |>.andThen (Simp.simp #[`wpSimp, ``and_true, ``true_and])   -- for rewriting with WP equality theorem, and some minor things
          |>.andThen (Simp.simp #[``Veil.not_if, ``Classical.not_not, ``Classical.not_imp, ``not_and, ``not_or, ``not_exists, ``Classical.not_forall])    -- for pushing negations down to get more rewriting opportunities
        let resBody ← withTraceNode (`veil.perf.extract.trSimp ++ nm) (fun _ => return s!"trSimp {nm}") do simp body
        -- (3) Construct the expression
        -- The expression for `act.ext.tr`; **TODO** register as a derived definition
        let trExpr ← instantiateMVars $ ← Meta.mkLambdaFVars (vs ++ xs) resBody.expr
        let attrs ← #[`actSimp, `nextSimp].mapM (fun attr => do elabAttr $ ← `(Parser.Term.attrInstance| $(Lean.mkIdent attr):ident))
        let trDef_fqn ← addVeilDefinition (toTransitionName nm) trExpr (attr := #[{name := `reducible}] ++ attrs)
        -- (4) Prove the equality theorem
        proveEqAboutBody body trDef_fqn (vs ++ xs) (← resBody.getProof) (toTransitionEqName nm) #[]
          (extraFVars := extraFVars)
        -- (5) Prove the derived_eq theorem: VeilM.toTransitionDerived act.ext = act.ext.tr
        -- by connecting `toWpEq` and `toTransitionEq` theorems
        -- Use the action's fully qualified name (nm is already the external mode name)
        let actionFqn ← getFullyQualifiedName nm
        let derivedDef ← derivedTransitionTemplate actionFqn allArgs
        -- Elaborate within the same binder context (vs are already bound)
        let derivedExpr ← withoutErrToSorry $ elabTermAndSynthesize derivedDef none
        trace[veil.debug] "[{decl_name%}] derivedExpr for derived_eq: {derivedExpr}"
        let proof ← do
          let wpEq_fqn ← resolveGlobalConstNoOverloadCore (toWpEqName nm)
          let heq1 ← Meta.mkAppOptM wpEq_fqn (vs.map some)
          let trEq_fqn ← resolveGlobalConstNoOverloadCore (toTransitionEqName nm)
          let heq2 ← Meta.mkAppOptM trEq_fqn (vs.map some)
          let res ← Meta.mkAppM ``derive_eq_template #[heq1, heq2]
          pure res
        let attrs ← #[`actSimp, `nextSimp].mapM (fun attr => do elabAttr $ ← `(Parser.Term.attrInstance| $(Lean.mkIdent attr):ident))
        proveEqAboutBody derivedExpr trDef_fqn vs proof (toDerivedEqName nm) attrs
          (extraFVars := extraFVars)

theorem enabled_derive_eq_template {act : VeilM m ρ σ α}
  {spec : (Int → Prop) → VeilSpecM ρ σ α}
  {pred : SProp ρ σ}
  {tr : Transition ρ σ}
  (heq1 : ∀ (handler : Int → Prop) (post : RProp α ρ σ) (r : ρ) (s : σ),
    [IgnoreEx handler| wp act post r s] = spec handler post r s)
  (heq2 : act.toTransitionDerived = tr)
  (heq3 : VeilSpecM.enabledDerived spec = pred) :
  tr.enabled = pred := by
  have heq1' : ∀ handler post, [IgnoreEx handler| wp act post] = spec handler post :=
    fun handler post => funext fun r => funext fun s => heq1 handler post r s
  subst tr pred ; rw [← VeilM.toTransitionDerived_sound, Transition.enabled_of_wp,
    VeilM.enabled_of_wp, VeilSpecM.enabledDerived, ← heq1', VeilM.enabledDerived]

open Meta in
private def defineEnabledByDerivingFromWp (mod : Module) (nm : Name) (dk : DeclarationKind) : TermElabM Unit :=
  withTraceNode (`veil.perf.extract.defineEnabled ++ nm) (fun _ => return s!"defineEnabled (derived) {nm}") do
  let sourceWpFqn ← getFullyQualifiedName (toWpName nm)
  let (allBinders, _, extraStart, extraStop) ← declarationAllBindersArgsWithExtraRange mod nm dk
  elabBinders allBinders $ fun vs => do
    -- Synthesize instances pending in the binder types (e.g. the `OfNat` of
    -- `Fin (bound + 1)`) before they get abstracted into the definition.
    Term.synthesizeSyntheticMVarsNoPostponing
    let extraFVars := vs.extract extraStart extraStop
    let e ← do
      let wp ← mkAppOptM sourceWpFqn (vs.map some)
      mkAppM ``VeilSpecM.enabledDerived #[wp]
    let e ← instantiateMVars e
    let simp := (Simp.dsimp #[``VeilSpecM.enabledDerived, ``Loom.Order.compl, ``Loom.Order.bot])
      |>.andThen (Simp.simp #[`wpSimp])
      |>.andThen (Simp.simp #[``Veil.not_if, ``Classical.not_not, ``Classical.not_imp, ``not_and, ``not_or, ``not_exists, ``Classical.not_forall])
      |>.andThen (Simp.simp #[``ite_self, ``and_true, ``true_and])
    let res ← withTraceNode (`veil.perf.extract.enabledSimp ++ nm) (fun _ => return s!"enabledSimp (derived) {nm}") do simp e
    let enabledExpr ← instantiateMVars $ ← Meta.mkLambdaFVars vs res.expr
    let attrs ← #[`nextSimp].mapM (fun attr => do elabAttr $ ← `(Parser.Term.attrInstance| $(Lean.mkIdent attr):ident))
    let enabledDef_fqn ← addVeilDefinition (toEnabledName nm) enabledExpr (attr := attrs)
    proveEqAboutBody e enabledDef_fqn vs (← res.getProof) (toEnabledEqName nm) #[]
      (extraFVars := extraFVars)

    -- Prove equality
    let proof ← do
      let wpEqFqn ← resolveGlobalConstNoOverloadCore (toWpEqName nm)
      let heq1 ← Meta.mkAppOptM wpEqFqn (vs.map some)
      let heq2 ← fetchTrDerivedEqExpr nm vs
      let heq3 ← res.getProof
      let res ← mkAppM ``enabled_derive_eq_template #[heq1, heq2, heq3]
      pure res
    let lhs ← do
      let (_, _, enabledOriginal) ← mkEnabledExpr nm vs
      pure enabledOriginal
    -- let eqProof ← instantiateMVars <| ← mkLambdaFVars vs proof
    -- let eqStatement ← instantiateMVars $ ← inferType eqProof
    -- let _ ← addVeilTheorem (toEnabledDerivedEqName nm) eqStatement eqProof
    proveEqAboutBody lhs enabledDef_fqn vs proof (toEnabledDerivedEqName nm) #[]
      (extraFVars := extraFVars)
where
  mkEnabledExpr (nm : Name) (vs : Array Expr) : TermElabM (Name × Expr × Expr) := do
    let trDef_fqn ← resolveGlobalConstNoOverloadCore (toTransitionName nm)
    let tr ← mkAppOptM trDef_fqn (vs.map some)
    let enabled ← mkAppM ``Transition.enabled #[tr]
    return (trDef_fqn, tr, enabled)
  -- fetchEnabledDerivedEqExpr (nm : Name) (vs : Array Expr) : TermElabM Expr := do
  --   let enabledDerivedEq_fqn ← resolveGlobalConstNoOverloadCore (toEnabledEqName nm)
  --   Meta.mkAppOptM enabledDerivedEq_fqn (vs.map some)
  fetchTrDerivedEqExpr (nm : Name) (vs : Array Expr) : TermElabM Expr := do
    let trDerivedEq_fqn ← resolveGlobalConstNoOverloadCore (toDerivedEqName nm)
    Meta.mkAppOptM trDerivedEq_fqn (vs.map some)

-- NOTE: Not sure if this can be used, since this is higher-order?
open Meta in
private def defineEnabledForNativeTransition (mod : Module) (nm : Name) (dk : DeclarationKind) : TermElabM Unit :=
  withTraceNode (`veil.perf.extract.defineEnabled ++ nm) (fun _ => return s!"defineEnabled (transition) {nm}") do
  let (allBinders, _, extraStart, extraStop) ← declarationAllBindersArgsWithExtraRange mod nm dk
  elabBinders allBinders $ fun vs => do
    -- Synthesize instances pending in the binder types (e.g. the `OfNat` of
    -- `Fin (bound + 1)`) before they get abstracted into the definition.
    Term.synthesizeSyntheticMVarsNoPostponing
    let extraFVars := vs.extract extraStart extraStop
    let (trDef_fqn, _, enabledOriginal) ← defineEnabledByDerivingFromWp.mkEnabledExpr nm vs
    let simp := (Simp.dsimp #[``Transition.enabled, trDef_fqn, ``id] { unfoldPartialApp := true : Meta.Simp.Config })
      |>.andThen (Simp.simp #[``decide_eq_true_iff, ])
    let res ← withTraceNode (`veil.perf.extract.enabledSimp ++ nm) (fun _ => return s!"enabledSimp (transition) {nm}") do simp enabledOriginal
    let enabledExpr ← instantiateMVars $ ← Meta.mkLambdaFVars vs res.expr
    let enabledDef_fqn ← addVeilDefinition (toEnabledName nm) enabledExpr
    -- let eqProof ← instantiateMVars <| ← mkLambdaFVars vs (← res.getProof)
    proveEqAboutBody enabledOriginal enabledDef_fqn vs (← res.getProof) (toEnabledDerivedEqName nm) #[]
      (extraFVars := extraFVars)

end AuxiliaryDefinitions

/-! ## Transition Weakening Lemma -/

/-- Generate the transition weakening theorem for this module. Called after `#gen_state`. -/
def Module.declareTransitionWeakeningLemma (mod : Module) : TermElabM Command := do
  let params := mod.parameters
  let paramBinders ← params.mapM (·.binder)
  let paramArgs ← params.mapM (·.arg)
  let polyParams := params.filter isAbstractStateLocalParam
  let polyBinders ← polyParams.mapM (·.binder)
  let polyArgs ← polyParams.mapM (·.arg)

  -- Prepare
  let sortIdents ← mod.uninterpretedParamIdents
  let abstractStateSortTerm ← `($fieldAbstractDispatcher $sortIdents*)
  let abstractStateTypeTerm ← `($stateIdent $abstractStateSortTerm)
  let theoryTy ← `($theoryIdent $sortIdents*)
  let hole ← `(term| _ )
  let specializedPolyArgs := specializeArgsForStateAbstractStx polyParams polyArgs theoryTy abstractStateTypeTerm abstractStateSortTerm hole

  -- Main variables and additional idents for proof sub-terms
  let [tr, act, pred, trDerivedEq, wpLocalEq, wpEq, r₀, s₀, s₁,
    auxhandler, auxpost, auxlocalRPropInst, auxr, auxs, auxx, auxth, auxst] :=
    [`tr, `act, `pred, `tr_derived_eq, `wp_local_eq, `wp_eq, `r₀, `s₀, `s₁,
      `handler, `post, `localRPropTC, `r, `s, `x, `th, `st].map mkVeilImplementationDetailIdent
    | unreachable!

  let absst ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $auxs)) abstractStateSortTerm
  let absst₀ ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $s₀)) abstractStateSortTerm
  let absst₁ ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $s₁)) abstractStateSortTerm

  -- Arguments
  let transitionTy ← `(∀ $[$polyBinders]*, $(mkIdent ``Transition) $environmentTheory $environmentState)
  let veilMStx ← `($(mkIdent ``VeilM) $(mkIdent ``Mode.external) $environmentTheory $environmentState)
  let actTy ← do
    let a := Syntax.mkApp veilMStx #[(mkIdent ``Unit)]
    `(∀ $[$polyBinders]*, $a)
  let actFullyApplied ← `(@$act $polyArgs*)
  let predTy ← do
    let intToProp ← `($(mkIdent ``Int) → Prop)
    let veilSpecMUnit ← `($(mkIdent ``VeilSpecM) $theoryTy $abstractStateTypeTerm $(mkIdent ``Unit))
    `($intToProp → $veilSpecMUnit)
  let trDerivedEqTy ← do
    let mainTy ← `($(mkIdent ``VeilM.toTransitionDerived) $actFullyApplied = @$tr $polyArgs*)
    `(∀ $[$polyBinders]*, $mainTy)
  let wpLocalEqTy ← do
    let mainTy ← do
      let wpLocalEqLhs ← `([IgnoreEx $auxhandler| $(mkIdent ``wp) $actFullyApplied $auxpost $auxr $auxs])
      let wpLocalEqRhs ← do
        let post ← AuxiliaryDefinitions.defineWpLocalEq.step3PostTerm mod auxx auxth auxst auxlocalRPropInst abstractStateSortTerm
        `($pred $auxhandler $post ($(mkIdent ``readFrom) $auxr) $absst)
      `($wpLocalEqLhs = $wpLocalEqRhs)
    let localRPropInstTypeStx ← `(@$localRPropTC $paramArgs* Prop ($auxpost $(mkIdent ``Unit.unit)))
    `(∀ $auxhandler:ident $auxpost:ident [$auxlocalRPropInst : $localRPropInstTypeStx]
        ($auxr : $environmentTheory) ($auxs : $environmentState), $mainTy)
  let wpEqTy ← do
    let mainTy ← `([IgnoreEx $auxhandler|
      $(mkIdent ``wp) (@$act $specializedPolyArgs*) $auxpost $auxr $auxs] =
        $pred $auxhandler $auxpost $auxr $auxs)
    `(∀ $auxhandler:ident $auxpost:ident
        ($auxr : $theoryTy) ($auxs : $abstractStateTypeTerm), $mainTy)
  let allBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := paramBinders ++ [
    (← `(bracketedBinder| ($r₀ : $environmentTheory)) ),
    (← `(bracketedBinder| ($s₀ : $environmentState)) ),
    (← `(bracketedBinder| ($s₁ : $environmentState)) ),
    (← `(bracketedBinder| ($tr : $transitionTy)) ),
    (← `(bracketedBinder| ($act : $actTy)) ),
    (← `(bracketedBinder| ($pred : $predTy)) ),
    (← `(bracketedBinder| ($trDerivedEq : $trDerivedEqTy)) ),
    (← `(bracketedBinder| ($wpLocalEq : $wpLocalEqTy)) ),
    (← `(bracketedBinder| ($wpEq : $wpEqTy)) ),
  ]

  -- Conclusion terms
  let conclusion ← `(@$tr $polyArgs* $r₀ $s₀ $s₁ → @$tr $specializedPolyArgs* ($(mkIdent ``readFrom) $r₀) $absst₀ $absst₁)

  -- Proof sub-terms
  let transIntermediate ← `([IgnoreEx (fun _ => $(mkIdent ``True))|
      $(mkIdent ``wp) $actFullyApplied
        (fun $auxx $auxr $auxs =>
          ¬($(mkIdent ``readFrom) $auxr = $(mkIdent ``readFrom) $r₀ ∧ $absst = $absst₁))
        $r₀ $s₀])
  let declareLocalRPropInst ← do
    let auxrr := mkVeilImplementationDetailIdent `rr
    let auxss := mkVeilImplementationDetailIdent `ss
    let post ← do
      let absst ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $auxs)) abstractStateSortTerm
      `(fun $auxr $auxs => ¬ ($(mkIdent ``readFrom) $auxr = $auxrr ∧ $absst = $auxss))
    let ty ← `(@$localRPropTC $paramArgs* Prop $post)
    let coreStx ← do
      let theoryFieldIdents : Array Ident := mod.immutableComponents.map fun sc => mkIdent sc.name
      let stateFieldIdents : Array Ident := mod.mutableComponents.map fun sc => mkIdent sc.name
      let fieldIdents : Array Ident := theoryFieldIdents ++ stateFieldIdents
      let fieldBinders : Array (TSyntax ``Lean.Parser.Term.funBinder) ← fieldIdents.mapM fun f =>
        `(Lean.Parser.Term.funBinder| $f)
      let body ← `(¬(⟨$[$theoryFieldIdents],*⟩ = $auxrr ∧ ⟨$[$stateFieldIdents],*⟩ = $auxss))
      mkFunSyntax fieldBinders body
    `(tactic| let _ ($auxrr : $theoryTy) ($auxss : $abstractStateTypeTerm) : $ty := {
      $(mkIdent `core):ident := $coreStx
      $(mkIdent `core_eq):ident := by intros ; dsimp
    })
  -- Build the command
  let cmd ← do
    let h := mkIdent `h
    `(command|theorem $transitionWeakeningLemma $[$allBinders]* : $conclusion := by
      $declareLocalRPropInst:tactic
      repeat rw [← $trDerivedEq:ident]
      unfold $(mkIdent ``VeilM.toTransitionDerived) $(mkIdent ``VeilSpecM.toTransitionDerived)
      simp only [$(mkIdent ``Loom.Cont.inv):ident, $(mkIdent ``Loom.Order.compl):ident]
      apply $(mkIdent ``contraposition):ident
      simp only [$(mkIdent ``Classical.not_not):ident]
      trans $transIntermediate
      · dsimp
        conv => rhs; rw [$wpLocalEq:ident]; rw [← $wpEq:ident]; dsimp only [$(mkIdent <| localRPropTCName ++ `core):ident]
        intro $h:ident ; refine Eq.mpr ?_ $h:ident
        apply congrArg (fun $auxpost => [IgnoreEx (fun _ => $(mkIdent ``True))|
          $(mkIdent ``wp) (@$act $specializedPolyArgs*) $auxpost ($(mkIdent ``readFrom) $r₀) $absst₀])
        funext $auxx $auxth $auxst
        try (simp +zetaDelta [$(mkIdent <| localRPropTCName ++ `core):ident] ; (try rw [$(mkIdent $ stateName ++ `ext_iff):ident]) ; try simp [$(mkIdent ``funext_iff):ident, $(mkIdent ``Classical.not_forall):ident])
      · dsimp only
        apply [IgnoreEx (fun _ => $(mkIdent ``True))| $(mkIdent ``wp_cons) ($(mkIdent `m) := $veilMStx)]
        simp only [$(mkIdent ``Loom.Order.pi_le_iff):ident, $(mkIdent ``Loom.Order.prop_le):ident]
        try grind
      )
  return cmd
where
  specializeArgsForStateAbstractStx (params : Array Parameter) (args : Array Term)
    (theoryStx stateStx fieldRepStx hole : Term) : Array Term :=
    params.zipWith (bs := args) fun p arg =>
      match p.kind with
      | .backgroundTheory => theoryStx
      | .environmentState => stateStx
      | .fieldConcreteType => fieldRepStx
      -- NOTE: The consideration here is that `definitionParameter` might
      -- not have correct type under different specialized types
      | .moduleTypeclass _ | .definitionParameter _ .typeclass => hole
      | _ => arg

open Meta AuxiliaryDefinitions in
/-- For an action's `.ext.tr`, generate a theorem:
`act.ext.tr r s s' → act.ext.tr (readFrom r) (toAbstractState (getFrom s)) (toAbstractState (getFrom s'))`
where `toAbstractState` converts `State χ` to `State (FieldAbstractType ...)` by
applying `(χ_rep _).get` to each field. -/
private def defineTransitionAbstract (mod : Module) (nm : Name) (dk : DeclarationKind)
  (notFromTransition? : Bool) : TermElabM Unit := do
  -- The approach here is hybrid: the statement is constructed at the `Expr` level,
  -- but the proof is done by tactics.
  let trFqn ← getFullyQualifiedName (toTransitionName nm)
  let (allModParams, actualParams) ← mod.declarationAllParams nm dk
  let allParams := allModParams ++ actualParams
  let allArgs ← allParams.mapM (·.arg)
  let allBinders ← allParams.mapM (·.binder)
  elabBinders allBinders fun vs => do
    let trPartialApp ← mkAppOptM trFqn (vs.map some)
    let trPartialApp ← etaExpand trPartialApp
    lambdaTelescope trPartialApp fun rss trApp => do
      unless rss.size == 3 do
        throwError "defineTransitionAbstract: expected body to have exactly 3 lambda binders (r, s, s'), got {rss.size}"
      let (r, s, s') := (rss[0]!, rss[1]!, rss[2]!)

      let readFromArg ← mkAppM ``readFrom #[r]
      let getFromArg ← mkAppM ``getFrom #[s]
      let getFromArg' ← mkAppM ``getFrom #[s']
      let theoryType ← (inferType readFromArg >>= instantiateMVars)
      let stateType ← (inferType getFromArg >>= instantiateMVars)
      let (abstractStateSortTerm, abstractStateSortExpr, abstractStateTypeExpr) ← mod.getAbstractStateRelated stateType

      let source := trApp
      let target ← do
        let funExpr ← mod.toAbstractStateFun abstractStateSortTerm stateType abstractStateTypeExpr
        let preState ← Core.betaReduce <| mkApp funExpr getFromArg
        let postState ← Core.betaReduce <| mkApp funExpr getFromArg'
        let targetArgs ← specializeArgsForStateAbstract allParams vs theoryType abstractStateTypeExpr abstractStateSortExpr
        Tactic.classical <|
          mkAppOptM trFqn <| targetArgs ++ #[some readFromArg, some preState, some postState]
      let sourceImpTarget ← mkArrow source target

      let proof ←
        if notFromTransition? then
          proveViaTransitionWeakeningLemma sourceImpTarget nm allParams vs allArgs rss
        else
          -- For "native transitions", the proof is much easier
          proveSourceImpliesTargetForNativeTransition sourceImpTarget trFqn nm
      let allFVars := vs ++ rss
      let statement ← mkForallFVars allFVars sourceImpTarget >>= instantiateMVars
      let proof ← mkLambdaFVars allFVars proof >>= instantiateMVars
      let _ ← addVeilTheorem (toTransitionAbstractName nm) statement proof
where
  proveAndCheck (tac : Term) (ty : Expr) (nm : Name) (step : String) : TermElabM Expr := do
    try
      let pf ← withoutErrToSorry $ elabTermAndSynthesize tac ty
      check pf
      instantiateMVars pf
    catch ex =>
      throwError m!"Failed to prove {step} for {nm} in defineTransitionAbstract, goal: {ty}, proof script: {tac}, error: {ex.toMessageData}"
  -- FIXME: This piece of code is a mixture of syntax construction and `Expr` construction, kind of mess
  /-- Prove `source → target` by applying the module's `_transitionWeakeningLemma`
  with the action's `derived_eq`, `wp_local_eq`, and `wp_eq` theorems. -/
  proveViaTransitionWeakeningLemma (goal : Expr) (nm : Name) (allParams : Array Parameter)
    (allArgExprs : Array Expr) (allArgs : Array Term) (rss : Array Expr) : TermElabM Expr := do
    let modParams := mod.parameters
    let modArgs ← modParams.mapM (·.arg)
    let polyParams := modParams.filter isAbstractStateLocalParam
    let polyArgs : Array Term := polyParams.map fun x => mkIdent <| x.name.appendAfter "_"
    let polyFunBinders ← polyParams.mapM fun x => `(Lean.Parser.Term.funBinder| $(mkIdent <| x.name.appendAfter "_"):ident)
    let hole ← `(term| _)
    let specializedArgsForTrAndAct := Module.declareTransitionWeakeningLemma.specializeArgsForStateAbstractStx allParams allArgs
      (polyParams.findIdx? (·.kind == .backgroundTheory) |>.map (polyArgs[·]!) |>.getD hole)
      (polyParams.findIdx? (·.kind == .environmentState) |>.map (polyArgs[·]!) |>.getD hole)
      (polyParams.findIdx? (·.kind == .fieldConcreteType) |>.map (polyArgs[·]!) |>.getD hole)
      hole
    let trStx ← do
      let body ← `(@$(mkIdent <| toTransitionName nm) $specializedArgsForTrAndAct*)
      mkFunSyntax polyFunBinders body
    let actStx ← do
      let body ← `(@$(mkIdent nm) $specializedArgsForTrAndAct*)
      mkFunSyntax polyFunBinders body
    let predArgs ← filterArgsByParams allParams (allArgs.zip allArgExprs) fun p (_, v) => do
      pure <| !(isAbstractStateLocalParam p) && !(← isDecidableDefParameter p v)
    let predArgs := predArgs.map (·.1)
    let predStx ← do
      `(@$(mkIdent <| toWpLocalPredName nm) $predArgs*)
    let derivedEqThm := toDerivedEqName nm
    let wpLocalEqThm := toWpLocalEqName nm
    let wpEqThm := toWpEqName nm
    let wpEqLocalThm := toWpEqLocalName nm
    let [tr, act, pred, trDerivedEq, wpLocalEq, wpEq] :=
      [`tr, `act, `pred, `tr_derived_eq, `wp_local_eq, `wp_eq].map mkVeilImplementationDetailIdent
      | unreachable!
    let rssIdents ← rss.mapM fun x => do
      let userName ← x.fvarId!.getUserName
      pure <| mkIdent userName
    let h := mkIdent `h
    -- `wp_eq` rewrites to the raw abstract-state `act.ext.wp`; connect that
    -- pointwise result to the pre-simplified `.wp_local_eq.pred` as well.
    let wpEqProof ← `(term| by intros ; rw [$(mkIdent wpEqThm):ident, $(mkIdent wpEqLocalThm):ident])
    -- NOTE: Below, `h` is not `applied` because `__veil_neutralize_decidable_inst` might
    -- unexpectedly simplify away certain things.
    let tac ← `(term| by
      classical
      have $h := @$transitionWeakeningLemma $modArgs* $rssIdents*
        ($tr := $trStx)
        ($act := $actStx)
        ($pred := $predStx)
        ($trDerivedEq := by intros; rw [$(mkIdent derivedEqThm):ident])
        ($wpLocalEq := by intros; rw [$(mkIdent wpLocalEqThm):ident])
        ($wpEq := $wpEqProof)
      __veil_neutralize_decidable_inst at *
      exact $h
      )
    proveAndCheck tac goal nm "source → target (via transitionWeakeningLemma)"
  proveSourceImpliesTargetForNativeTransition (goal : Expr) (trFqn nm : Name) : TermElabM Expr := do
    let h := mkIdent `h
    -- Idea: the two sides should really equal modulo decidable instances
    let tac ← `(term| by
      intro $h:ident
      refine Eq.mpr ?_ $h:ident
      dsimp only [$(mkIdent trFqn):ident]
      __veil_neutralize_decidable_inst at *
      rfl)
    proveAndCheck tac goal nm "source → target (native transition case)"

def Module.defineTransitionAbstractForNext (mod : Module) : TermElabM Unit := do
  -- Completely syntax-based approach here
  let actions := mod.actions
  if actions.isEmpty then
    return
  -- Sanity check
  for act in actions do
    let _ ← resolveGlobalConstNoOverloadCore <| toTransitionAbstractName <| toExtName act.name

  -- Prepare
  let [r₀, s₀, s₁, r₀', s₀', s₁', idxs] := [`r₀, `s₀, `s₁, `r₀', `s₀', `s₁', `idxs].map mkVeilImplementationDetailIdent | unreachable!
  let sortIdents ← mod.uninterpretedParamIdents
  let abstractStateSortTerm ← `($fieldAbstractDispatcher $sortIdents*)
  let abstractStateTypeTerm ← `($stateIdent $abstractStateSortTerm)
  let theoryTy ← `($theoryIdent $sortIdents*)
  let hole ← `(term| _ )

  let absr₀ ← `($(mkIdent ``readFrom) $r₀)
  let absst₀ ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $s₀)) abstractStateSortTerm
  let absst₁ ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $s₁)) abstractStateSortTerm

  let some dk := mod._declarations[assembledNextName]?
    | throwError "simplifyLocalRPropCore: {assembledNextName} not found in module declarations"
  let (params, _) ← mod.declarationAllParams assembledNextName dk
  let binders ← params.mapM fun x => x.binder >>= mkImplicitBinder
  let allBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := binders ++ [
    (← `(bracketedBinder| ($r₀ : $environmentTheory)) ),
    (← `(bracketedBinder| ($s₀ : $environmentState)) ),
    (← `(bracketedBinder| ($s₁ : $environmentState)) ),
    (← `(bracketedBinder| ($idxs : $(mkIdent ``List) ($(mkIdent ``Fin) $(Syntax.mkNatLit actions.size)))) )]

  let res ← actions.mapM fun s => do
    let tr := Lean.mkIdent <| toTransitionName <| toExtName s.name
    let (allModParams, actualParams) ← mod.declarationAllParams s.name s.declarationKind
    let allParams := allModParams ++ actualParams
    let allArgs ← allParams.mapM (·.arg)
    let actualBinders ← actualParams.mapM fun x => x.binder >>= bracketedBinderToFunBinder
    let specializedArgs := Module.declareTransitionWeakeningLemma.specializeArgsForStateAbstractStx allParams allArgs theoryTy abstractStateTypeTerm abstractStateSortTerm hole
    let lhs ← mkFunSyntax actualBinders <| ← `(term| @$tr $allArgs* $r₀ $s₀ $s₁)
    let rhs ← mkFunSyntax actualBinders <| ← `(term| @$tr $specializedArgs* $r₀' $s₀' $s₁')
    let placeholders := Array.replicate actualParams.size hole
    let trPair ← `(⟨[$placeholders,*], ($lhs, $rhs)⟩)
    let thm ← mkFunSyntax actualBinders <| ← `(@$(mkIdent <| toTransitionAbstractName <| toExtName s.name) $allArgs* $r₀ $s₀ $s₁)
    pure (trPair, thm)
  let (actionTrPairs, actionTrAbstractProofs) := res.unzip
  let bigAndProof := actionTrAbstractProofs.foldr (β := Term) (init := mkIdent ``True.intro) fun pf acc =>
    Syntax.mkApp (mkIdent ``And.intro) #[pf, acc]
  -- Long list literals can postpone elaboration of the pairs needed to type the proof.
  let body ←
    `(letI $r₀' := $absr₀
      letI $s₀' := $absst₀
      letI $s₁' := $absst₁
      let_mvar% ?pairs := [$actionTrPairs,*];
      $(mkIdent ``IteratedPred.bigor_exists_implies) ?pairs
        (wait_if_contains_mvar% ?pairs; $bigAndProof) $idxs)
  elabBinders allBinders fun vs => do
    let proof ← withoutErrToSorry <| elabTermAndSynthesize (← `(by classical exact $body)) none
    let proof ← Meta.mkLambdaFVars vs proof >>= instantiateMVars
    let statement ← Meta.inferType proof
    discard <| addVeilTheorem (toTransitionAbstractName assembledNextName) statement proof

-- NOTE: Currently, the following only works for actions
open Meta AuxiliaryDefinitions in
private def defineEnabledLocalEq (mod : Module) (nm : Name) (dk : DeclarationKind) : TermElabM Unit := do
  -- Derived from `wp_local_eq`, which is not generated for every action (e.g. when the
  -- type of a `pick` binder mentions state); its absence has already been reported.
  let hasWpLocalEq ← try
      discard <| resolveGlobalConstNoOverloadCore (toWpLocalEqName nm); pure true
    catch _ => pure false
  unless hasWpLocalEq do return
  let (allModParams, actualParams) ← mod.declarationAllParams nm dk
  let allParams := allModParams ++ actualParams
  let allArgs ← allParams.mapM (·.arg)
  let allBinders ← allParams.mapM (·.binder)

  let sortIdents ← mod.uninterpretedParamIdents
  let abstractStateSortTerm ← `($fieldAbstractDispatcher $sortIdents*)
  let abstractStateTypeTerm ← `($stateIdent $abstractStateSortTerm)
  let theoryTy ← `($theoryIdent $sortIdents*)
  let hole ← `(term| _ )

  let [r, s] := [`r, `s].map mkVeilImplementationDetailIdent | unreachable!
  let absr ← `($(mkIdent ``readFrom) $r)
  let absst ← mod.toAbstractStateBodyStx (← `($(mkIdent ``getFrom) $s)) abstractStateSortTerm
  let allBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := allBinders ++ [
    (← `(bracketedBinder| ($r : $environmentTheory)) ),
    (← `(bracketedBinder| ($s : $environmentState)) )
  ]

  let enabledName := toEnabledName nm
  let lhsStx ← `($(mkIdent ``Transition.enabled) (@$(mkIdent <| toTransitionName nm) $allArgs*) $r $s)
  let rhsStx ← do
    let specializedArgs := Module.declareTransitionWeakeningLemma.specializeArgsForStateAbstractStx allParams allArgs theoryTy abstractStateTypeTerm abstractStateSortTerm hole
    `(@$(mkIdent enabledName) $specializedArgs* $absr $absst)
  elabBinders allBinders fun vs => do
    let eqStx ← `(by classical exact ($lhsStx = $rhsStx))
    trace[veil.debug] "Defining {toEnabledLocalEqName nm} with statement: {eqStx}"
    let statement ← withoutErrToSorry <| elabTermAndSynthesize eqStx (some <| .sort .zero)
    let dsimps := #[``VeilSpecM.enabledDerived, ``Loom.Order.compl, ``Loom.Order.bot].map mkIdent
    let tac ← `(tacticSeq|
      rw [$(mkIdent <| toEnabledDerivedEqName nm):ident]
      repeat rw [← $(mkIdent <| toEnabledEqName nm):ident]
      veil_dsimp only [$[$dsimps:ident],*]
      try (refine $(mkIdent ``congrArg) $(mkIdent ``Not) ?_)
      try (conv => rhs ; rw [$(mkIdent <| toWpEqLocalName nm):ident])
      try (conv => lhs ; rw [← $(mkIdent <| toWpEqName nm):ident] ; rw [$(mkIdent <| toWpLocalEqName nm):ident])
      try (__veil_neutralize_decidable_inst ; (try rfl)))
    trace[veil.debug] "Proof for {toEnabledLocalEqName nm}: {tac}"
    -- Without error recovery a failing step or a leftover goal throws, which the caller
    -- reports as a warning, instead of being logged as an error in the user's file.
    let goal ← mkFreshExprSyntheticOpaqueMVar statement
    let remaining ← Tactic.run goal.mvarId! (Tactic.withoutRecover <| Tactic.evalTactic tac)
    unless remaining.isEmpty do
      throwError "unsolved goals{indentD (MessageData.joinSep (remaining.map MessageData.ofGoal) Format.line)}"
    let proof ← instantiateMVars goal
    let statement ← mkForallFVars vs statement >>= instantiateMVars
    let proof ← mkLambdaFVars vs proof >>= instantiateMVars
    let enabledSimpAttr ← elabAttr $ ← `(Parser.Term.attrInstance| enabledSimp ↓ )
    let _ ← addVeilTheorem (toEnabledLocalEqName nm) statement proof (attr := #[enabledSimpAttr])

/-! ## Procedure elaboration -/

private def withVeilModeVar (bi : BinderInfo) (k : Expr → TermElabM α) : TermElabM α :=
  Meta.withLocalDecl veilModeVar.getId bi (mkConst ``Mode) k

/-- Elaborate `body` under `br`, and obtain its extra parameters. -/
def elabProcedureCore (vs : Array Expr) (pi : ProcedureInfo) (br : Option (TSyntax ``Lean.explicitBinders)) (body : Term) (addModeArg : Bool := true) : TermElabM (Array Parameter × Expr) := withExporting (isExporting := true) do
  -- Matchers generated while elaborating an action must have public names as
  -- well as public bodies, so extraction can unfold them in an importing module.
  withDeclName ((← getCurrNamespace) ++ pi.nameInMode .none) do
  let brs ← Option.stxArrMapM br toFunBinderArray
  let stx ← mkFunSyntax brs body
  try
    withVeilModeVar BinderInfo.default fun mode => do
    /- We want to throw an error if anything fails or is missing during elaboration. -/
    withoutErrToSorry $ do
    let (decInstsMvars, e) ← elabTermDecidable pi.name stx (dsimpSubReaderSubStateRefl >=> foldFieldRepresentationGet)
    /- The state/theory openings conservatively bind every field for every
    statement. This removes unused lets to keep the term as small as possible. -/
    let e ← eraseUnusedLets e
    let (decInsts, mvars) := decInstsMvars.unzip
    let e ← Meta.mkLambdaFVarsImplicit ((if addModeArg then #[mode] else #[]) ++ vs ++ mvars) e (binderInfoForMVars := BinderInfo.instImplicit) >>= instantiateMVars
    -- `e` should not contain any metavariable; capture the error here
    if e.hasMVar then
      throwError "mvar(s) exist in the elaborated expression. Consider adding more type annotations."
    -- NOTE: Doing `dsimp` on `act.do`, `act` or `act.ext` will inline
    -- `let` bindings, which _might_ lead to performance issues
    return (← decInsts.mapIdxM (fun i p => mvarToParam pi.name i p), e)
  catch ex =>
    throwError "Error in action {pi.name}: {← ex.toMessageData.toString}"
where
  mvarToParam (inAction : Name) (i : Nat) (typeSyntax : Term) : TermElabM Parameter := do
    return { kind := .definitionParameter inAction .typeclass, name := Name.mkSimple s!"{inAction}_dec_{i}", «type» := typeSyntax, userSyntax := .missing }

def elabProcedureBody (vs : Array Expr) (pi : ProcedureInfo) (br : Option (TSyntax ``Lean.explicitBinders)) (l : ActionSyntax) : TermElabM (Array Parameter × Expr) := do
  let body ← `(veil_do $(mkIdent pi.name) in $environmentTheory, $environmentState in $l)
  elabProcedureCore vs pi br body

def elabTransitionTerm (vs : Array Expr) (pi : ProcedureInfo) (br : Option (TSyntax ``Lean.explicitBinders)) (t : Term) : TermElabM (Array Parameter × Expr) := do
  let body ← `(@$(mkIdent ``id) ($(mkIdent ``Transition) $environmentTheory $environmentState) ($t))
  elabProcedureCore vs pi br body (addModeArg := false)

def elabProcedureInMode (pi : ProcedureInfo) (mode : Mode) : TermElabM (Name × Expr) := do
  let doNm_fullyQualified ← getFullyQualifiedName $ (pi.nameInMode .none)
  let mut body := mkAppN (mkConst doNm_fullyQualified) #[mode.expr]
  /- The external mode of an action always returns `Unit`. -/
  if mode == Mode.external then
    body ← Meta.forallTelescope (← Meta.inferType body) fun ks _ => do
      Meta.mkLambdaFVars ks $ ← Meta.mkAppM' (mkConst ``VeilM.returnUnit) #[(mkAppN body ks)]
  let res ← (Simp.unfold #[doNm_fullyQualified]) body
  return (pi.nameInMode mode, res.expr)

def Module.registerProcedureSpecification [Monad m] [MonadError m] (mod : Module) (ps : ProcedureSpecification) : m Module := do
  mod.throwIfAlreadyDeclared ps.name
  return { mod with procedures := mod.procedures.push ps, _declarations := mod._declarations.insert ps.name (.procedure ps.info) }

private def Module.registerDerivedActionDefinition [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (mod : Module) (base : ProcedureSpecification) (mode? : Option Mode) : m (Module × DeclarationKind) := do
  let derivedName := base.info.nameInMode mode?
  mod.throwIfAlreadyDeclared derivedName
  let derivedDefKind := match mode? with | .none => .actionDoLike | .some _ => .actionLike
  let declKind := .derivedDefinition derivedDefKind {base.name}
  let derivedDef : DerivedDefinition := { name := derivedName, kind := derivedDefKind, params := base.params, extraParams := base.extraParams, derivedFrom := {base.name}, stx := .none }
  let mod ← mod.registerDerivedDefinition derivedDef
  return (mod, declKind)

/-- Define the WP-based verification definitions of the external view of an
initializer or action: its WP, its transition (unless the action is given in
transition form), and its transition weakening theorem. -/
private def Module.defineExternalVerificationDefinitions (mod : Module) (pi : ProcedureInfo)
    (extKind : DeclarationKind) (deriveTransition? : Bool) : TermElabM Unit := do
  let nmExt := pi.nameInMode Mode.external
  AuxiliaryDefinitions.defineWp mod nmExt .external extKind deriveTransition?
  if deriveTransition? then
    AuxiliaryDefinitions.defineTransition mod nmExt extKind
    AuxiliaryDefinitions.defineEnabledByDerivingFromWp mod nmExt extKind
    try
      defineEnabledLocalEq mod nmExt extKind
    catch ex =>
      logWarning m!"unable to generate enabled local eq theorem for {nmExt}: {ex.toMessageData}"
  else
    AuxiliaryDefinitions.defineEnabledForNativeTransition mod nmExt extKind
  try
    defineTransitionAbstract mod nmExt extKind deriveTransition?
  catch ex =>
    logWarning m!"unable to generate transition weakening theorem for {nmExt}: {ex.toMessageData}"

register_option veil.experimental.parallelActionWP : Bool := {
  defValue := false
  descr := "Elaborate each action's external verification definitions on a Lean worker. \
    Their global simp entries are published at #gen_spec."
}

register_option veil.experimental.parallelActionDo : Bool := {
  defValue := false
  descr := "Elaborate ordinary action bodies and their internal view on Lean workers. \
    Register their inferred parameters in source order before assembling the specification."
}

register_option veil.experimental.skipInternalActionWP : Bool := {
  defValue := false
  descr := "Generate an action's internal WP only when another procedure directly calls its internal view. \
    The external WP and the internal WPs of procedures and the initializer are generated normally."
}

private structure ActionWorker (α : Type) where
  ref : Syntax
  result : Task (Option (Except Unit α))

private def ActionWorker.wait (worker : ActionWorker α) : CommandElabM α := do
  match worker.result.get with
  | some (.ok value) => return value
  -- The worker's snapshot already reports the original exception at its source.
  | some (.error ()) => throwAbortCommand
  | none => throwErrorAt worker.ref "parallel action elaboration was interrupted"

private def forkActionWorker (name : Name) (generate : CommandElabM α) :
    CommandElabM (ActionWorker α) := do
  let branch ← (← getEnv).addConstAsync name .defn
  let cancel ← IO.CancelToken.new
  let result ← IO.Promise.new
  let work ← Command.wrapAsyncAsSnapshot (desc := s!"elaborating {name}")
      (cancelTk? := some cancel) fun () => do
    setEnv branch.asyncEnv
    try
      let value ← generate
      -- commitCheckEnv also publishes nested constants in this declaration's prefix.
      branch.commitCheckEnv (← getEnv)
      result.resolve (.ok value)
    catch ex =>
      result.resolve (.error ())
      throw ex
  setEnv branch.mainEnv
  let task ← BaseIO.asTask (work ())
  Command.logSnapshotTask { stx? := none, task, cancelTk? := some cancel }
  return { ref := ← getRef, result := result.result? }

private initialize actionWorkers : EnvExtension (NameMap (Array (ActionWorker ActionWorkerDeclarations))) ←
  registerEnvExtension (pure {})

private def Module.startActionWorker (mod : Module) (pi : ProcedureInfo)
    (extKind : DeclarationKind) (deriveTransition : Bool) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ pi.nameInMode Mode.external
  let worker ← forkActionWorker name <| liftTermElabM <| Term.withDeclName name <|
    collectActionWorkerDeclarations do
      let (nmExt, eExt) ← elabProcedureInMode pi Mode.external
      discard <| addVeilDefinition nmExt eExt (attr := #[{name := `actSimp}])
      mod.defineExternalVerificationDefinitions pi extKind deriveTransition
  modifyEnv (actionWorkers.modifyState · fun workers =>
    workers.insert mod.name ((workers.find? mod.name).getD #[] |>.push worker))

/-- Publish the simp attributes in source order before assembling the spec. -/
def Module.finishActionWorkers (mod : Module) : CommandElabM Unit := do
  let some workers := (actionWorkers.getState (← getEnv)).find? mod.name | return
  modifyEnv (actionWorkers.modifyState · (·.erase mod.name))
  for worker in workers do
    withRef worker.ref do
      let decls ← worker.wait
      liftTermElabM <| publishActionWorkerDeclarations decls

/-! ## Deferred WP generation (`veil.deferVCGeneration`)

A procedure declared with the option set records what its WP generation needs
instead of generating it. The first verification command generates the
deferred definitions (see `Module.ensureVerificationSpec`). The option may also
be turned off partway through a module: then the next procedure declared, or
`#gen_spec` run, without it first generates the deferred definitions, so that
everything from there on behaves as if the option had never been set. -/

/-- What `defineProcedureCore` needs to generate the verification definitions
of a procedure later, as if it had generated them at the declaration. -/
private structure DeferredWPGeneration where
  /-- The module right after the procedure was registered. -/
  mod : Module
  info : ProcedureInfo
  intKind : DeclarationKind
  extKind : DeclarationKind
  deriveTransition : Bool
  /-- Options and open declarations in effect at the declaration. -/
  options : Options
  openDecls : List OpenDecl
  ref : Syntax

/-- The deferred procedures of each Veil module, in declaration order.
**This state is not exported**: a deferred module's verification definitions exist
downstream only if a verification command generated them. -/
private initialize deferredWPGenerationExt : EnvExtension (NameMap (Array DeferredWPGeneration)) ←
  registerEnvExtension (pure {})

/-- Generate the verification definitions deferred by `veil.deferVCGeneration`
in declaration order, each under the options and open declarations it was
declared with. Called by the first verification command, and by a declaration
or `#gen_spec` after the option was turned off. -/
def Module.generateDeferredWPs (mod : Module) : CommandElabM Unit := do
  let some pending := (deferredWPGenerationExt.getState (← getEnv)).find? mod.name | return
  modifyEnv (deferredWPGenerationExt.modifyState · (·.erase mod.name))
  for d in pending do
    withRef d.ref <| withScope (fun scope => { scope with
        opts := d.options, openDecls := d.openDecls, currNamespace := mod.name }) do
      try
        -- Like the eager path, each procedure gets its own heartbeat budget
        -- (`liftTermElabM` resets it) and its declaration-time recursion limit.
        liftTermElabM <| withTheReader Core.Context
            (fun ctx => { ctx with maxRecDepth := maxRecDepth.get d.options }) do
          AuxiliaryDefinitions.defineWp d.mod (d.info.nameInMode Mode.internal) .internal
            d.intKind d.deriveTransition
          if d.info matches .initializer | .action _ _ then
            d.mod.defineExternalVerificationDefinitions d.info d.extKind d.deriveTransition
      catch ex =>
        if ex.isInterrupt then throw ex
        logException ex

private initialize internalActionWPs : EnvExtension (NameMap (Array DeferredWPGeneration)) ←
  registerEnvExtension (pure {})

/-- A callee's internal WP can be needed to simplify the caller's WP. Generate
it before compiling the caller, using the callee's original options and scope. -/
private def Module.generateCalledActionWPs (mod : Module) (body : Expr) : CommandElabM Unit := do
  let some pending := (internalActionWPs.getState (← getEnv)).find? mod.name | return
  let used := body.getUsedConstantsAsSet
  let (called, rest) := pending.partition fun d =>
    used.contains (mod.name ++ d.info.nameInMode Mode.internal) ||
      used.contains (mod.name ++ d.info.nameInMode .none)
  for d in called do
    withRef d.ref <| withScope (fun scope => { scope with
        opts := d.options, openDecls := d.openDecls, currNamespace := mod.name }) do
      liftTermElabM <| withTheReader Core.Context
        (fun ctx => { ctx with maxRecDepth := maxRecDepth.get d.options }) do
        AuxiliaryDefinitions.defineWp d.mod (d.info.nameInMode Mode.internal) .internal
          d.intKind d.deriveTransition
  modifyEnv (internalActionWPs.modifyState · (·.insert mod.name rest))

def Module.discardUnusedActionWPs (mod : Module) : CommandElabM Unit :=
  modifyEnv (internalActionWPs.modifyState · (·.erase mod.name))

private def defineInternalView (pi : ProcedureInfo) (body : Expr) : TermElabM Unit := do
  let nmDo := pi.nameInMode .none
  discard <| addVeilDefinition nmDo body (attr := #[{name := `reducible}])
  let (nmInt, eInt) ← elabProcedureInMode pi Mode.internal
  discard <| addVeilDefinition nmInt eInt (attr := #[{name := `actSimp}])

def Module.defineProcedureCore (mod : Module) (pi : ProcedureInfo)
    (eDo : Expr) (ps : ProcedureSpecification) (deriveTransition? : Bool)
    (internalViewReady := false) : CommandElabM Module := do
  withTraceNode `veil.perf.extract (fun _ => return s!"defineProcedureCore {pi.name}") do
    let opts ← getOptions
    let deferWP := veil.deferVCGeneration.get opts
    let isAction := pi matches .action _ _
    let parallel := !deferWP && isAction && veil.experimental.parallelActionWP.get opts
    let skipInternal := !deferWP && isAction && veil.experimental.skipInternalActionWP.get opts
    -- Earlier declarations may have deferred their definitions before the option changed.
    unless deferWP do mod.generateDeferredWPs
    mod.generateCalledActionWPs eDo
    let mod ← mod.registerProcedureSpecification ps
    let (mod, _doKind) ← mod.registerDerivedActionDefinition ps .none
    let intKind := ps.declarationKind
    let (mod, extKind) ← mod.registerDerivedActionDefinition ps Mode.external
    liftTermElabM do
      unless internalViewReady do defineInternalView pi eDo
      unless deferWP || skipInternal do
        AuxiliaryDefinitions.defineWp mod (pi.nameInMode Mode.internal) .internal intKind deriveTransition?
      if !parallel && (pi matches .initializer | .action _ _) then do
        let (nmExt, eExt) ← elabProcedureInMode pi Mode.external
        discard <| addVeilDefinition nmExt eExt (attr := #[{name := `actSimp}])
        unless deferWP do
          mod.defineExternalVerificationDefinitions pi extKind deriveTransition?
    if parallel then
      mod.startActionWorker pi extKind deriveTransition?
    if deferWP || skipInternal then
      let d : DeferredWPGeneration := {
        mod, info := pi, intKind, extKind, deriveTransition := deriveTransition?
        options := opts, openDecls := ← getOpenDecls, ref := ps.userSyntax }
      let ext := if deferWP then deferredWPGenerationExt else internalActionWPs
      modifyEnv (ext.modifyState · fun m =>
        m.insert mod.name (((m.find? mod.name).getD #[]).push d))
    return mod

private structure ActionBody where
  specification : ProcedureSpecification
  term : Expr
  assertions : Array Assertion
  declarations : ActionWorkerDeclarations

private structure PendingActionBody where
  name : Name
  scope : Command.Scope
  worker : ActionWorker ActionBody
  predictedAssertionEnd : AssertionId
  assertionEnd : Task (Option (Except Unit AssertionId))

private initialize actionBodyWorkers : EnvExtension (NameMap (Array PendingActionBody)) ←
  registerEnvExtension (pure {})

/-- Install action metadata in source order. Body elaboration can infer extra
parameters, but choosing their canonical names must use the live module. -/
def Module.finishActionBodies (mod : Module) : CommandElabM Module := do
  let some workers := (actionBodyWorkers.getState (← getEnv)).find? mod.name | return mod
  modifyEnv (actionBodyWorkers.modifyState · (·.erase mod.name))
  let mut mod := mod
  for task in workers do
    mod ← withRef task.worker.ref <| withScope (fun _ => task.scope) do
      let body ← task.worker.wait
      publishWorkerAssertions body.assertions
      liftTermElabM <| publishActionWorkerDeclarations body.declarations
      let (mod, extraParams) ← liftTermElabM <| mod.canonicalizeExtraParams body.specification.extraParams
      let spec := { body.specification with extraParams }
      mod.defineProcedureCore spec.info body.term spec true (internalViewReady := true)
    localEnv.modifyModule (fun _ => mod)
  return mod

private partial def countAssertionSyntax (stx : Syntax) : Nat :=
  let here := if stx.isOfKind ``requireDo || stx.isOfKind ``assertDo then 1 else 0
  stx.getArgs.foldl (fun count child => count + countAssertionSyntax child) here

private def Module.startActionBody (mod : Module) (pi : ProcedureInfo)
    (br : Option (TSyntax ``Lean.explicitBinders)) (spec : Option ActionSyntax)
    (body : ActionSyntax) (stx : Syntax) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ pi.name
  let actionBinders ← (← mod.declarationBaseParams (.procedure pi)).mapM (·.binder)
  let params ← explicitBindersToParameters br pi.name
  let previous := ((actionBodyWorkers.getState (← getEnv)).find? mod.name).bind (·.back?)
  let predictedStart ← match previous with
    | some task => pure task.predictedAssertionEnd
    | none => pure (← globalEnv.get).assertions.maxId
  let predictedEnd := predictedStart + Int.ofNat (countAssertionSyntax body.raw)
  let assertionEnd ← IO.Promise.new
  let worker ← forkActionWorker name do
    try
      let elaborate (start : AssertionId) := do
        startAssertionWorker start
        liftTermElabMWithBinders actionBinders fun vs => elabProcedureBody vs pi br body
      -- The command thread's syntax count lets the bodies start independently.
      -- A macro or the do elaborator can change how many assertions are allocated.
      -- Check the exact starting ID before publishing any declarations.
      let saved ← get
      let attempt ← try
        pure (.ok (← elaborate predictedStart) : Except Exception _)
      catch ex =>
        pure (.error ex)
      let start ← match previous with
        | none => pure predictedStart
        | some task =>
          match task.assertionEnd.get with
          | some (.ok start) => pure start
          | _ => throwAbortCommand
      let (extraParams, term) ← if start == predictedStart then
        match attempt with
        | .ok result => pure result
        | .error ex => throw ex
      else
        set saved
        elaborate start
      let assertions ← getWorkerAssertions
      assertionEnd.resolve (.ok (start + Int.ofNat assertions.size))
      let declarations ← liftTermElabM <| collectActionWorkerDeclarations <| defineInternalView pi term
      return { specification := ⟨pi, params, extraParams, spec, body, stx⟩, term, assertions, declarations }
    catch ex =>
      assertionEnd.resolve (.error ())
      throw ex
  let pending : PendingActionBody := {
    name := pi.name, scope := ← getScope, worker, predictedAssertionEnd := predictedEnd
    assertionEnd := assertionEnd.result? }
  modifyEnv (actionBodyWorkers.modifyState · fun m =>
    m.insert mod.name ((m.find? mod.name).getD #[] |>.push pending))

def Module.defineProcedure (mod : Module) (pi : ProcedureInfo) (br : Option (TSyntax ``Lean.explicitBinders)) (spec : Option ActionSyntax) (l : ActionSyntax) (stx : Syntax) : CommandElabM Module := do
  let opts ← getOptions
  if (pi matches .action _ _) && veil.experimental.parallelActionDo.get opts &&
      !veil.deferVCGeneration.get opts then
    let pending := ((actionBodyWorkers.getState (← getEnv)).find? mod.name).getD #[]
    let refersTo (task : PendingActionBody) (part : Syntax) : Bool :=
      if part.isIdent then
        let id := part.getId.eraseMacroScopes
        task.name.isPrefixOf id || (mod.name ++ task.name).isPrefixOf id
      else false
    let mod ← if pending.any (fun task => task.name == pi.name || (stx.find? (refersTo task)).isSome) then
        mod.finishActionBodies
      else pure mod
    mod.throwIfAlreadyDeclared pi.name
    mod.startActionBody pi br spec l stx
    return mod
  let mod ← mod.finishActionBodies
  let actionBinders ← (← mod.declarationBaseParams (.procedure pi)).mapM (·.binder)
  let (extraParams, eDo) ← liftTermElabMWithBinders actionBinders $ fun vs => elabProcedureBody vs pi br l
  let (mod, extraParams) ← liftTermElabM $ mod.canonicalizeExtraParams extraParams
  let ps := ProcedureSpecification.mk pi (← explicitBindersToParameters br pi.name) extraParams spec l stx
  mod.defineProcedureCore pi eDo ps true

/-- When `act` is given in the transition form, `act.ext.tr` will be defined
based on its syntax, and `act.do`, `act` and `act.ext` will be defined
using `Transition.toVeilM`. -/
def Module.defineTransition (mod : Module) (pi : ProcedureInfo) (br : Option (TSyntax `Lean.explicitBinders)) (t : Term) (stx : Syntax) : CommandElabM Module := do
  let mod ← mod.finishActionBodies
  -- Obtain `extraParams` so we can register the action
  let actionBinders ← (← mod.declarationBaseParams (.procedure pi)).mapM (·.binder)
  let (extraParams, eTr) ← liftTermElabMWithBinders actionBinders $ fun vs => elabTransitionTerm vs pi br t
  let (mod, extraParams) ← liftTermElabM $ mod.canonicalizeExtraParams extraParams
  let eDo ← liftTermElabM do
    let tmp ← withVeilModeVar BinderInfo.implicit fun mode => do
      Meta.lambdaTelescope eTr fun xs eTrBody => do
        -- get rid of the `id` wrapper; we can do this via `dsimp`-like
        -- things, but this is more direct
        let eTrBody := match_expr eTrBody with
          | id _ a => a
          | _ => eTrBody
        let body ← Meta.mkAppOptM ``Transition.toVeilM #[.some mode, .none, .none, .none, .none, .some eTrBody]
        let body ← (Simp.dsimp #[``Transition.toVeilM]) body
        Meta.mkLambdaFVars (#[mode] ++ xs) body.expr
    instantiateMVars tmp
  -- FIXME: How to define the `l` in `ps`? Might need to change the definition of `ProcedureSpecification`
  let ps := ProcedureSpecification.mk pi (← explicitBindersToParameters br pi.name) extraParams .none /- this is not correct -/ ⟨t.raw⟩ stx
  let _nmTr_fullyQualified ← liftTermElabM $ addVeilDefinition (toTransitionName <| toActName pi.name .external) eTr
  mod.defineProcedureCore pi eDo ps false

end Veil
