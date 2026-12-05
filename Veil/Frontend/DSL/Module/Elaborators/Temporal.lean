module

public meta import Veil.Frontend.DSL.Module.Elaborators.Verification
public meta import Lentil

public meta section

open Lean Parser Elab Command Term
namespace Veil

/-- Freeze notation that would lose its macro rules outside the declaring file
or scope. Leave global syntax to the temporal elaborators: for example, they
interpret the dots in `Enabled (send · dst)` as unbound action arguments. -/
private partial def exportFormula (env : Environment) (stx : Syntax) : MacroM (Syntax × Bool) :=
    Macro.withIncRecDepth stx do
  let .node info kind args := stx | return (stx, false)
  if let rule :: _ := macroAttribute.getEntries env kind then
    let stack := macroAttribute.ext.ext.getState env
    let scopedRule := stack.stateStack.head?.any fun top => top.activeScopes.any fun ns =>
      (stack.scopedEntries.map.find? ns).any fun entries => entries.any (·.declName == rule.declName)
    let localRule := (env.setExporting false).contains rule.declName && (env.getModuleIdxFor? rule.declName).isNone
    if localRule || scopedRule then
      if let some expanded ← withRef stx (expandMacro? stx) then
        let (result, nested) ← exportFormula env expanded
        return (result, nested || (Parser.getParserCategory? env `tlfml).any (·.kinds.contains kind))
  let children ← args.mapM (exportFormula env)
  return (.node info kind (children.map Prod.fst), children.any Prod.snd)

/-- Use Lean's quotation representation for global candidates. Local binders still
take precedence when the ordinary temporal elaborators consume the identifier. -/
private partial def resolveFormulaNames (stx : Syntax) : TermElabM Syntax := do
  match stx with
  | .ident info raw id [] =>
    let globals ← resolveGlobalName id (enableLog := false)
    return .ident info raw id (globals.map fun (decl, fields) => .decl decl fields)
  | .node info kind args => return .node info kind (← args.mapM resolveFormulaNames)
  | _ => return stx

/-- The inferred domains in one speculative elaboration of a fragment property.
They are local to the probe and never exported. -/
private initialize probedDomains : EnvExtension (Array (Ident × Expr)) ←
  registerEnvExtension (pure #[])

syntax (name := temporalDomainProbe) "veil_temporal_domain% " Lean.Parser.ident : term

elab_rules : term
  | `(veil_temporal_domain% $x:ident) => do
    let ty ← Meta.mkFreshTypeMVar
    modifyEnv fun env => probedDomains.modifyState env (·.push (x, ty))
    return ty

private partial def markInferredDomains (s : Syntax) : TermElabM Syntax := do
  match (⟨s⟩ : TSyntax `tlfml) with
  | `(tlfml| ∀ $x:ident, $f) =>
    let f := (⟨← markInferredDomains f⟩ : TSyntax `tlfml)
    return (← `(tlfml| ∀ $x:ident : veil_temporal_domain% $x, $f)).raw
  | `(tlfml| ∃ $x:ident, $f) =>
    let f := (⟨← markInferredDomains f⟩ : TSyntax `tlfml)
    return (← `(tlfml| ∃ $x:ident : veil_temporal_domain% $x, $f)).raw
  | _ =>
    let .node info kind args := s | return s
    return .node info kind (← args.mapM markInferredDomains)

/-- Probe all implicit domains together, so inner domains see the actual outer
binders. Leave regular target-specific diagnostics to the two temporal elaborators. -/
private def checkFragmentDomains (mod : Module) (f : TSyntax `tlfml) : TermElabM Unit :=
    withoutModifyingState <| withEnableInfoTree false do
  let marked ← markInferredDomains f
  if marked == f.raw then return
  let mut bs ← mod.parameters.mapM (·.binder)
  for field in mod.immutableComponents do
    bs := bs.push (← `(bracketedBinder| ($(mkIdent field.name) : $(← field.typeStx))))
  for act in mod.actions do
    unless (f.raw.find? fun s => s.isIdent && s.getId == act.name).isSome do continue
    let params ← exportDeclarationBinders (mod.name ++ act.name)
      (mod.parameters.size + act.extraParams.size) act.params
    let ps ← params.mapM (·.binder)
    let rel ← `($environmentState → $environmentState → Prop)
    let ty ← if ps.isEmpty then pure rel else `(∀ $ps:bracketedBinder*, $rel)
    bs := bs.push (← `(bracketedBinder| ($(mkIdent act.name) : $ty)))
  elabBinders bs fun _ => do
    let expected ← elabType (← `($(mkCIdent ``Lentil.pred) $environmentState))
    let body : TSyntax `tlfml := ⟨marked⟩
    withOptions (veil.temporal.moduleAtoms.set · true) do
      discard <| elabTerm (← `([tlfml| $body])) (some expected)
      Term.synthesizeSyntheticMVars (postpone := .no) (ignoreStuckTC := true)
    for (x, domain) in probedDomains.getState (← getEnv) do
      let domain ← instantiateMVars domain
      if domain.hasMVar || domain.hasSorry then
        throwErrorAt x "cannot infer the type of temporal binder `{x}` in this file. Write `{x} : T` to specify the domain."

/-- Declare a temporal property for proving, model checking, or both. -/
@[command_elab Veil.temporalDeclaration]
def elabTemporalDeclaration : CommandElab := fun stx => do
  let mut mod ← getCurrentModule (errMsg := "You cannot declare a temporal property outside of a Veil module!")
  if mod.isSpecFinalized then
    throwErrorAt stx "Declare temporal properties before `#gen_spec` in the specification of module `{mod.name}`."
  mod ← mod.ensureStateIsDefined
  let (only?, name?, formula) ← match stx with
    | `(command|temporal $[(only := $t:ident)]? $[$name:propertyName]? $f:tlfml) => pure (t, name, f)
    | _ => throwUnsupportedSyntax
  let target ← match only? with
    | none => pure TemporalTarget.both
    | some t => match t.getId with
      | `verify => pure .verify
      | `check => pure .check
      | _ => throwErrorAt t "expected `verify` (only prove the property) or `check` (only model check it)"
  let name ← match name? with
    | some n => pure n.getPropertyName
    | none => fragmentDefaultName (.mkSimple s!"temporal_{mod.temporalProperties.size}")
  let (expanded, expandedMacro) ← liftMacroM <| exportFormula (← getEnv) formula
  if (← localEnv.get).openedFragment?.isSome && target.needsVerify then
    liftTermElabM <| checkFragmentDomains mod ⟨expanded⟩
  let exportedFormula := ⟨← liftTermElabM (resolveFormulaNames expanded)⟩
  let tp : TemporalProperty :=
    { name, formula := ⟨expanded⟩, exportedFormula, declaringModule := ← getMainModule, expandedMacro,
      visibleActions := mod.actions.map (·.name),
      target, userSyntax := stx, openDecls := ← getOpenDecls,
      checkPending := target.needsCheck,
      verifyPending := target.needsVerify }
  mod ← mod.registerTemporalProperty tp
  liftCoreM <| rememberTemporalInstances (mod.name ++ name)
  localEnv.modifyModule (fun _ => mod)

private def Module.getStatementForTemporalTheorems [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
  (mod : Module) (propName : Name) : m (Name × Array (TSyntax `Lean.Parser.Term.bracketedBinder) × Term) := do
  unless mod.verifiableTemporalProperties.any (·.name == propName) do
    if mod.temporalProperties.any (·.name == propName) then
      throwError s!"Temporal property '{propName}' is only model checked, so it has nothing to prove"
    throwError s!"No temporal property named '{propName}' declared in module {mod.name}"
  -- Build the proof obligation:
  --   ∀ (sorts...) (typeclasses...) (th : Theory),
  --     rts.assumptions th →
  --     pred_implies (systemBehavior rts th) (<propName> th)
  -- Use the same binders as the temporal definition.
  let (allModParams, _) ← mod.declarationAllParams propName .temporalProperty
  let allBinders ← allModParams.mapM fun p => p.binder >>= mkImplicitBinder
  -- Build the syntax of the theorem
  let thId := mkIdent `th
  let thBinder ← `(bracketedBinder| ($thId : $environmentTheory))
  -- Construct the behavior predicate directly using Init and Next
  -- (avoiding relationalTransitionSystem which restricts ρ/σ to concrete types)
  -- behavior = ⌜ Init th ⌝ ∧ □ ⟨ NextStep th ⟩ ∧ □ ⌜ Invariants th ⌝
  -- Get the module-level args for Init and NextStep
  let initRef ← do
    let ((_, initModArgs), _) ← mod.declarationSplitBindersArgs assembledInitName
      (mod._derivedDefinitions[assembledInitName]!.declarationKind)
    `(@$assembledInit $initModArgs* $thId)
  let nextStepRef ← do
    let ((_, nextStepModArgs), _) ← mod.declarationSplitBindersArgs assembledNextStepName
      (mod._derivedDefinitions[assembledNextStepName]!.declarationKind)
    `(@$assembledNextStep $nextStepModArgs* $thId)
  -- Also include □⌜Invariants⌝ so the user can use safety invariants in liveness proofs
  let invRef ← do
    let ((_, invModArgs), _) ← mod.declarationSplitBindersArgs assembledInvariantsName
      (mod._derivedDefinitions[assembledInvariantsName]!.declarationKind)
    `(@$assembledInvariants $invModArgs* $thId)
  let behavior ← `([tlfml| ⌜ $initRef ⌝ ∧ □ ⟨ $nextStepRef ⟩ ∧ □ ⌜ $invRef ⌝ ])
  let hassBinder ← do
    let hassId := mkIdent `hass
    -- Assumptions also has module params; pass them explicitly
    let ((_, assumpModArgs), _) ← mod.declarationSplitBindersArgs assembledAssumptionsName
      (mod._derivedDefinitions[assembledAssumptionsName]!.declarationKind)
    `(bracketedBinder| ($hassId : @$assembledAssumptions $assumpModArgs* $thId))
  let propRef ← do
    let allArgs ← allModParams.mapM (·.arg)
    `(@$(mkIdent propName) $allArgs* $thId)
  let thmName := propName ++ `_proof
  let thmType ← `($(mkIdent `Lentil.pred_implies) $behavior $propRef)
  pure (thmName, allBinders ++ #[thBinder, hassBinder], thmType)

/-- Generate the theorem `<p>._proof`. Its proof starts with the prelude
`tstart hInit hNext hInv` and `tdsimp only [p]`, followed by the user's tactics. As for
`elabProveVeilInvariantGoal`, `@[incremental]` keeps the command's snapshot bundle
available for Lean's theorem/tactic elaborators, and the generated syntax stays the
same across proof edits, so that they reuse the prelude and the unchanged prefix of
the proof. -/
@[command_elab Veil.proveTemporalBy, incremental]
def elabProveTemporalBy : CommandElab := fun stx => do
  let (name, rbrack, tacs) ← match stx with
    | `(command|prove_temporal_by [$name:ident]%$rbrack $tacs:tacticSeq) => pure (name, rbrack, tacs)
    | _ => throwUnsupportedSyntax
  let mod ← getCurrentModule (errMsg := "prove_temporal_by must be inside a Veil module!")
  let propName := name.getId.eraseMacroScopes
  -- Key quotation hygiene by the property. The default seed includes the whole
  -- command's text, so editing a tactic would change generated names.
  withInitQuotContext (some (hash (← getCurrNamespace, propName))) do
    -- Anchor generated syntax to the property name: the whole command's end
    -- position moves on proof edits. The user's tactics retain their own positions.
    withRef name do
      -- Hide the snapshot bundle from the helper declarations of deferred
      -- preparation; see `elabProveVeilInvariantGoal`.
      let mod ← withReader (fun ctx => { ctx with snap? := none }) <|
        mod.ensureVerificationSpec name
      let (thmName, allBinders, thmType) ← mod.getStatementForTemporalTheorems propName
      -- The end of the header, `]`, should show the goal after the prelude.
      let entry : TSyntax `tactic := ⟨(← `(tactic| skip)).raw.setInfo rbrack.getHeadInfo⟩
      let steps := tacticSeqSteps tacs
      -- The prelude names the conjuncts `⌜ Init ⌝`, `□ ⟨ NextStep ⟩` and `□ ⌜ Invariants ⌝`
      -- of the behavior, for the user's tactics to refer to, and unfolds the property.
      let cmd ← `(command|
        theorem $(mkIdent thmName) $[$allBinders]* : $thmType := by
          tstart $(mkIdent `hInit) $(mkIdent `hNext) $(mkIdent `hInv)
          tdsimp only [$(mkIdent propName):ident]
          $entry:tactic
          $steps;*)
      -- Delegate directly to Lean's theorem/tactic elaborators, which reuse the
      -- snapshots of the prelude and of the unchanged tactics.
      elabCommand cmd

open Term in
@[term_elab kw_fetch_temporal_theorem_body]
def elabFetchTemporalTheoremBody : TermElab := fun stx expectedType => do
  let mod ← getCurrentModule (errMsg := "temporal_theorem_body_of% must be inside a Veil module!")
  mod.throwIfSpecNotFinalized
  let propName ← match stx with
    | `(temporal_theorem_body_of% $i:ident) => pure i.getId.eraseMacroScopes
    | _ => throwUnsupportedSyntax
  let (_, allBinders, thmType) ← mod.getStatementForTemporalTheorems propName
  let final ← `(∀ $[$allBinders]*, $thmType)
  elabTerm final expectedType

end Veil
