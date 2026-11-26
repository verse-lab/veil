module

public meta import Veil.Frontend.DSL.Module.Util
public meta import Veil.Frontend.DSL.Module.Names
public import Veil.Core.Tools.ModelChecker.ExecutionOutcome
public import Veil.Frontend.DSL.Action.Semantics.WP
public import Veil.Frontend.DSL.Action.Semantics.Capabilities

public import Veil.Frontend.DSL.State.Types

public section

open Lean Elab Command Term Meta Lean.Parser

namespace Veil.Extract

meta section FrontendExtraction

syntax injectBindersStx := "injection_begin" bracketedBinder* "injection_end"

/-- Options of `#gen_executable`, passed on to the `#extract` it runs. -/
structure ExecutableConfig where
  /-- Whether the actions dispatched by `NextAct` take the theory and the state borrowed (`@&`);
  see `specializeAndExtractExternalActions`. -/
  borrowArgs : Bool := true
  deriving Repr

declare_command_config_elab elabExecutableConfig ExecutableConfig

namespace Preprocessing

attribute [dsimpFieldRepresentationGet ↓] FieldRepresentation.get
  instFinmapLikeAsFieldRep IteratedArrow.curry
  Equiv.coe_fn_mk Function.comp IteratedProd'.equiv IteratedProd.toIteratedProd'
attribute [dsimpFieldRepresentationSet ↓] FieldRepresentation.setSingle
  instFinmapLikeAsFieldRep FieldRepresentation.FinmapLike.setSingle'
  IteratedArrow.curry IteratedProd'.equiv Equiv.coe_fn_mk IteratedProd.toIteratedProd' IteratedArrow.uncurry List.foldr
  IteratedProd.foldMap FieldUpdatePat.footprintRaw IteratedProd.zipWith Option.elim List.foldl

-- ad-hoc subprocedure for finding the target `State.Label.toDomain/toCodomain`
private def getLocalDSimpTargets (a b : Expr) : Array Name := Id.run do
  let mut res := #[]
  if let some nm := a.getAppFn.constName? then res := res.push nm
  if let some nm := b.getAppFn.constName? then res := res.push nm
  pure res

dsimproc_decl simpFieldRepresentationGet (Veil.FieldRepresentation.get _) := fun e => do
  let_expr FieldRepresentation.get a b c inst d := e | return .done e
  let inst' ← whnfI inst
  trace[veil.debug] m!"[{decl_name%}]: {e}, with inst = {inst'}"
  let e' := mkAppN (mkConst ``FieldRepresentation.get) #[a, b, c, inst', d]
  let res ← Veil.Simp.dsimp (#[`dsimpFieldRepresentationGet] ++ getLocalDSimpTargets a b) {} e'
  -- Not `.done`: when this runs before the subterms are visited (as in `veil_dsimp%`),
  -- that would skip the arguments `e` is applied to, which can hold reads as well
  -- (`pc (nxt i)` in a `Decidable` instance).
  return .continue res.expr

dsimproc_decl simpFieldRepresentationSetSingle (Veil.FieldRepresentation.setSingle _ _ _) := fun e => do
  let_expr FieldRepresentation.setSingle a b c inst fa v fc := e | return .done e
  let inst' ← whnfI inst
  trace[veil.debug] m!"[{decl_name%}]: {e} with inst = {inst'}"
  let e' := mkAppN (mkConst ``FieldRepresentation.setSingle) #[a, b, c, inst', fa, v, fc]
  let res ← Veil.Simp.dsimp (#[`dsimpFieldRepresentationSet] ++ getLocalDSimpTargets a b) {} e'
  return .done res.expr

end Preprocessing

/-
NOTE: The following approach for generating specialized versions of
actions and their extracted counterparts is __based on syntax manipulation__.
Therefore, it is inherently hacky and fragile.

If the specialization is done by "injecting elaboration gadgets" (e.g.,
`delta$`, `veil_dsimp%`), then it must be done in a separate `def`.
Currently, it is done where each `act.ext` appears in the syntax
(i.e., the same timing as when `NextAct` is defined).

A difficulty here is the substitution of the specialized variables
(e.g., `χ`, `χ_rep`, `χ_rep_lawful`) at the syntax level. The current
solution is to insert `letI` for them before they are used.

Further checks:
- It might be more principled and simpler (?) to do this at the `Expr` level.
- Since doing simplification that preserves the definitional equality
  is already tricky, we might as well do some more aggressive simplifications
  that requires a non-trivial proof of equality.

-/

/-- A term built by `buildingTermWithInjectionAndParameterSpecialized`, together
with the call convention its binder structure implies.

Specializing a parameter turns it into a `letI` rather than a binder, so a caller
must not supply it. Both fields are read off the same segmentation, and the
constructor is private, so the two cannot disagree. -/
structure SpecializedTerm where
  private mk ::
  /-- The definition's body. -/
  body : Term
  /-- The binders a call site supplies positionally, in order. -/
  explicitParams : Array Parameter

/-- Apply a specialized definition to the arguments its binders call for. The
parameters keep the names they were bound under, so this is the call to make
from inside a definition that binds the same parameters. -/
def SpecializedTerm.callSyntax [Monad m] [MonadQuotation m] (d : SpecializedTerm) (f : Ident) : m Term := do
  `($f $(← d.explicitParams.mapM (·.arg))*)

/-- What `veil_parametric_post_extraction_process%` is applied to. The caller states it: the term alone
does not tell an extraction rule from executable code, nor code with field accesses from
code that only passes its instances on. -/
inductive ReindexTarget where
  /-- The extraction rule `p.extracted` of a parametric procedure `p`, which returns a
  `ConstrainedExtractResult`. Its executable code, with the field accesses specialized, becomes
  `p.extracted.reindexed`; the rule keeps its abstract-state `Decidable` parameters. -/
  | procedureRule
  /-- An extracted action or initializer: executable code. Its field accesses are specialized
  and its `Decidable` parameters are reindexed. -/
  | executable
  /-- `NextAct.extracted`. It has no field accesses of its own and passes its `Decidable`
  parameters on to the actions it calls. Reindexing them carries the concrete-state instances up
  towards the model checker. The types of its new parameters keep `abs` folded: a transition
  system passes its own instances to them as `fun s => R (abs s)`, and its reindexing only
  recognizes that form. -/
  | dispatcher
  /-- `enumerableTransitionSystem` or `pickSource`: a dispatcher whose `Decidable` parameters the
  model checker supplies at its call site. After reindexing, `abs` is unfolded in the types of
  its parameters, so that the instances the checker synthesizes read the fields through
  `FieldRepresentation.get`, which `veil_dsimp_field_reads%` specializes. -/
  | transitionSystem

syntax reindexTargetStx := &"procedure_rule" <|> &"executable" <|> &"dispatcher" <|> &"transition_system"

def ReindexTarget.toSyntax [Monad m] [MonadQuotation m] : ReindexTarget → m (TSyntax ``reindexTargetStx)
  | .procedureRule => `(reindexTargetStx| procedure_rule)
  | .executable => `(reindexTargetStx| executable)
  | .dispatcher => `(reindexTargetStx| dispatcher)
  | .transitionSystem => `(reindexTargetStx| transition_system)

def ReindexTarget.ofSyntax [Monad m] [MonadError m] : TSyntax ``reindexTargetStx → m ReindexTarget
  | `(reindexTargetStx| procedure_rule) => pure .procedureRule
  | `(reindexTargetStx| executable) => pure .executable
  | `(reindexTargetStx| dispatcher) => pure .dispatcher
  | `(reindexTargetStx| transition_system) => pure .transitionSystem
  | stx => throwErrorAt stx "unknown reindexing target"

/-- `veil_parametric_post_extraction_process% target abs t` processes the extracted parametric
term `t`, removing the state abstraction `abs` from its executable code. `target` says what `t`
is; see `ReindexTarget`.

It changes a `Decidable` instance parameter of `t` from `R : (a : Sa) → Decidable (P a)` to
`Rχ : (s : Sc) → Decidable (P (abs s))`. We call this change from an abstract state argument to a
concrete one *reindexing*. It applies when every use of `R` can be rewritten from `R (abs s)` to `Rχ s`.
Passing `abs s` to `R` can build the whole abstract state even when `P` reads just one field.
With `Rχ`, the caller can supply a decision procedure that reads that field directly from `s`.

The same traversal specializes reads in the executable body. For a procedure rule or executable
code, a separate `dsimp` then specializes writes and unfolds abstractions used as whole states.

NOTE: In executable code, `(p.extracted …).val` becomes a call to `p.extracted.reindexed`.
See the comment at `mkAuxDefinitionFor` in `elabParametricPostExtractionProcess` for why the procedure
needs a separate definition. -/
syntax (name := parametricPostExtractionProcessStx) "veil_parametric_post_extraction_process% " reindexTargetStx term:max term : term

section Specialization

variable [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadTrace m] [MonadOptions m] [AddMessageContext m]
  (baseParams extraParams : Array Parameter)
  (injectedBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder))
  (finalBody : Term)

def buildingTermWithInjectionAndParameterSpecialized
  (specializedTo : Parameter → Option Term) (specializeBody : Term → m Term := pure) : m SpecializedTerm := do
  let baseSegments := segmentingParameters baseParams
  let extraSegments := segmentingParameters extraParams
  let body ← do
    let part1 ← mkFunctionWithSegments extraSegments finalBody
    -- Reindex the `Decidable` instance parameters while the instances used by
    -- `instFieldRepresentation` are in scope, then drop any unused injected binders.
    let part2 ← `(remove_unused_binders% $injectedBinders* => $(← specializeBody part1))
    mkFunctionWithSegments baseSegments part2
  -- Read the call convention off the same segmentation that emitted the
  -- binders: `Sum.inl` segments became binders, `Sum.inr` ones became `letI`s.
  -- `mkFunctionWithSegments` puts the base binders outside the extra ones, so
  -- this order matches the order arguments are applied in. The injected binders
  -- in between are all instance binders, so they are never positional.
  let binderParams (segs : Array (Sum (Array Parameter) (Parameter × Term))) : Array Parameter :=
    segs.flatMap fun seg => match seg with | .inl ps => ps | .inr _ => #[]
  -- NOTE: We cannot simply switch `callSyntax` to `@` and pass all these parameters:
  -- injected binders are absent from these segments, and `remove_unused_binders%`
  -- drops unused ones. Ordinary application lets Lean infer the retained instances.
  let explicit := (binderParams baseSegments ++ binderParams extraSegments).filter (·.isExplicit)
  return ⟨body, explicit⟩
where
 segmentingParameters (params : Array Parameter) : Array (Sum (Array Parameter) (Parameter × Term)) := Id.run do
  let mut res : Array (Sum (Array Parameter) (Parameter × Term)) := #[]
  let mut tmpArr : Array Parameter := #[]
  for p in params do
    match specializedTo p with
    | some t =>
      if !tmpArr.isEmpty then
        res := res.push (Sum.inl tmpArr)
        tmpArr := #[]
      res := res.push (Sum.inr (p, t))
    | none =>
      tmpArr := tmpArr.push p
  if !tmpArr.isEmpty then
    res := res.push (Sum.inl tmpArr)
  return res
 mkFunctionWithSegments (segments : Array (Sum (Array Parameter) (Parameter × Term))) (body : Term) : m Term := do
  segments.foldrM (init := body) fun seg curBody => do
    match seg with
    | Sum.inl params =>
      let binders ← params.mapM fun (a : Parameter) => a.binder >>= bracketedBinderToFunBinder
      mkFunSyntax binders curBody
    | Sum.inr (p, t) =>
      -- Instance problems in the body may unfold these values, e.g. `χ` when synthesizing the
      -- capabilities of a parametric action (`specializeAndExtractSingle`)
      `(letI $(mkIdent p.name) : $p.type := instantiate_mvars% $t
        $curBody)

def buildingTermWithχSpecialized
  (χ χ_rep χ_rep_lawful : Term)
  (specializedToOther : Parameter → Option Term := fun _ => none)
  (specializeBody : Term → m Term := pure) : m SpecializedTerm := do
  -- HACK: `χ` depends on `injectedBinders`, so split `baseParams` accordingly.
  -- There seems no better way to do so
  let idx := baseParams.findIdx fun p => p.kind == .fieldConcreteType
  buildingTermWithInjectionAndParameterSpecialized (baseParams.take idx)
    (baseParams.drop idx ++ extraParams)
    injectedBinders finalBody (specializeBody := specializeBody) fun p =>
    match p.kind with
    | .fieldConcreteType => some χ
    | .moduleTypeclass .fieldRepresentation => some χ_rep
    | .moduleTypeclass .lawfulFieldRepresentation => some χ_rep_lawful
    | _ => specializedToOther p

/-- With `reindex`, the body goes through `veil_parametric_post_extraction_process%` as `target`. -/
def buildingTermWithDefaultχSpecialized (mod : Module) (target : ReindexTarget)
  (specializedToOther : Parameter → Option Term := fun _ => none)
  (reindex : Bool := !mod._parametricProcedures.isEmpty) : m SpecializedTerm := do
  let rep ← `($instFieldRepresentation $(← mod.uninterpretedParamIdents)*)
  buildingTermWithχSpecialized baseParams extraParams injectedBinders finalBody
    (← `(($fieldConcreteDispatcher $(← mod.uninterpretedParamIdents)*)))
    rep
    (← `($instLawfulFieldRepresentation $(← mod.uninterpretedParamIdents)*))
    specializedToOther fun body => do
      unless reindex do return body
      let abs ← `($(mkIdent stateAbstractName) ($fieldRepresentation := $rep))
      `(veil_parametric_post_extraction_process% $(← target.toSyntax) ($abs) $body)

end Specialization

section SimplifyingFieldRepresentationComponents

-- Ideally, we should not require this, but the `DefEq` check during
-- typeclass resolution seems to really have difficulty without this.
-- NOTE: This simplification still seems incomplete (it doesn't perform
-- certain beta-reductions), but `DefEq` checking seems to work fine with this,
-- as long as `simpFieldRepresentationGet` and `simpFieldRepresentationSetSingle`
-- are applied.
open Tactic in
/-- Simplify the types of `Decidable` instance arguments in the local context. -/
scoped elab "veil_dsimp_decidable_instances_before_extraction" : tactic => withMainContext do
  let mut targets : Array Ident := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    let ltype := ldecl.type
    if ltype.getForallBody.isAppOfArity ``Decidable 1 then
      targets := targets.push (mkIdent ldecl.userName)
  if targets.isEmpty then return
  let simps := #[``Preprocessing.simpFieldRepresentationSetSingle, ``Preprocessing.simpFieldRepresentationGet].map Lean.mkIdent
  evalTactic <| ← `(tactic| dsimp -$(mkIdent `failIfUnchanged) only [$[$simps:ident],*] at $targets:ident* )

/-- `veil_dsimp_field_reads% t` simplifies the field reads in `t`, instance
arguments included.

It wraps the call that runs the model checker. That call is where the
`Decidable` instances of invariants, and of the `require` conditions that
actions take as instance parameters, are synthesized for the concrete field
representation. Otherwise each read in them,
`FieldRepresentation.get (instFieldRepresentation … f) fc`, would rebuild
the representation of field `f` and go through its generic `get` every time
the condition is checked. -/
macro (name := dsimpFieldReadsStx) "veil_dsimp_field_reads% " t:term : term =>
  `(veil_dsimp% -$(mkIdent `zeta) +$(mkIdent `instances)
    [$(mkIdent ``Preprocessing.simpFieldRepresentationGet)] $t)

/-- Given the full name of `State.__veil_abstract`, recognize a read
`State.X (State.__veil_abstract … s) a₁ … aₙ`, with the projection either a projection function
or an `Expr.proj`. Return the constructor argument for `X` that unfolding the abstraction gives,
`FieldRepresentation.get … (State.X s)`, and the arguments `a₁ … aₙ` the projection is applied to,
which the caller applies to the specialized read. -/
def abstractRead? (abstractName : Name) (e : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let some proj ← (if e.getAppFn'.isProj then pure (some e)
    else reduceProjOf? e (· == abstractName.getPrefix))   -- `abstractName.getPrefix` is `State`
    | return none
  -- Get `.X` (as `i`) and `State.__veil_abstract … s` from the projection.
  let .proj _ i st := proj.getAppFn' | return none
  -- Check that the call is indeed to `State.__veil_abstract`.
  unless st.isAppOf' abstractName do return none
  -- Unfold that call to expose the `State.mk` containing the reads of all fields.
  let some unfolded ← unfoldDefinition? st | return none
  -- Take the `State.mk` argument for field `i`.
  let some field ← projectCore? unfolded.headBeta i | return none
  return some (field, proj.getAppArgs)

/-- Use the `dsimp` rules in
`simps` to simplify projections of the form `State.X (State.__veil_abstract … s)` in `e`.

Such a projection reduces to `FieldRepresentation.get … (State.X s)`.
Specializing the read means simplifying `get` using the representation
instance for `X`. For example, if the instance defines `get` as `id`,
the read simplifies to `State.X s`.

If `dsimp` unfolds `State.__veil_abstract … s` at a read, it can
specialize *every* field in the resulting `State.mk` before the projection
selects `X`. Across different reads, this can specialize the same field
repeatedly, even at sites that read another field.

To avoid this work, `specializeAbstractReads` recognizes the
projection first. It unfolds `State.__veil_abstract … s` to pick out
`FieldRepresentation.get … (State.X s)` from the constructor, then
specializes only that read.

The traversal also visits instance arguments, and tries `rewriteDecidableApp`
before looking for a field projection. During reindexing, the callback rewrites
`R (abs s)` to `Rχ s`, including when the application is the `Decidable`
argument of `ite` or `decide`. -/
def specializeAbstractReads (abstractName : Name) (simps : Array Name) (e : Expr)
    (rewriteDecidableApp : Expr → MetaM (Option Expr)) : MetaM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap ExprStructEq Expr)
  -- `ite` and `decide` take applications such as `R (abs s)` as instance arguments, and the
  -- instances synthesized inside an action read fields too.
  let (result, _) ← transformWithCache e {} (skipInstances := false) (pre := fun e => do
    if (← isProof e) then return .done e
    if let some app ← rewriteDecidableApp e then return .continue (some app)
    let some (field, remainingArgs) ← abstractRead? abstractName e | return .continue
    let_expr FieldRepresentation.get _ _ _ _ fieldValue := field | return .continue
    let getter := field.appFn!    -- must be an `app` due to the line above
    let key : ExprStructEq := { val := getter }
    let spec ← match (← cache.get)[key]? with
      | some spec => pure spec
      | none => do
        let spec ← withLocalDeclD `d (← inferType fieldValue) fun d => do
          let r ← Veil.Simp.dsimp simps { zeta := false, failIfUnchanged := false } (mkApp getter d)
          mkLambdaFVars #[d] r.expr
        cache.modify (·.insert key spec)
        pure spec
    let read := spec.beta #[fieldValue]
    if remainingArgs.isEmpty then return .done read
    -- The read of a function field is often a lambda: apply it without leaving a redex,
    -- as no `dsimp` reduces one inside an instance argument.
    return .continue (some (read.beta remainingArgs)))
  return result

-- FIXME: This several steps seem to also appear in different places, maybe define
-- it somewhere else as a public helper?
private def elabExtractedTerm (t : Term) (expectedType? : Option Expr) : TermElabM Expr := do
  let e ← withSynthesize (postpone := .partial) do elabTerm t expectedType?
  synthesizeSyntheticMVars
  instantiateMVars e

end SimplifyingFieldRepresentationComponents

section ReindexingForDecidableInstances

/-!
For a parametric procedure (not including action) `p` returning `α`, the generated types below show one
reindexed `Decidable` parameter. `Sa` and `Sc` are the abstract and concrete state
types, and `abs : Sc → Sa`. The other parameters are omitted.

```lean
p.extracted :
  … → [R : (a : Sa) → Decidable (P a)] → … →
  MultiExtractor.ConstrainedExtractResult κ (VeilExecM Mode.internal ρ σ)
    (VeilMultiExecM κ ExId ρ σ) findOf (p …)

p.extracted.reindexed :
  … → [Rχ : (s : Sc) → Decidable (P (abs s))] → … →
  VeilMultiExecM κ ExId ρ σ α
```

Note that *`p.extracted.reindexed` is generated before `p.extracted`*.
The extraction rule can adapt its abstract-state instance `R` to `Rχ` by
composing it with `abs`. If instead we wanted to adapt `Rχ` back to `R` through `abs`, we would need
to find a concrete state `s` with `abs s = a` for every abstract state `a`.
That choice requires more than the map `abs : Sc → Sa` supplied to the elaborator.

While elaborating `p.extracted`, `mkAuxDefinitionFor` first registers the executable
definition `p.extracted.reindexed`. The elaborator then returns the result structure
with a call to that definition in `.val`, passing `fun s => R (abs s)`, and the original
proof in `.proof`. Lean registers `p.extracted` after elaborating this body.

The elaborator will create the `.reindexed` definition even for
a procedure with no `Decidable` parameters to reindex.
-/

/-- Walk `params` from outermost to innermost. For each eligible `Decidable` binder,
introduce a concrete-state local with `withLocalDecl` and recurse inside its scope.
This keeps all the new locals in scope for the single call to `rewriteBody`.
Return the rewritten function and the arguments for checking it at the original parameters.

Set `allowBinderReplacement` to `true` when the rewritten function may expose
concrete-state `Decidable` parameters, as for executable actions. Set it to `false`
for `p.extracted` so the extraction rule keeps its original abstract-state parameters. -/
private def bindReindexedDecidableParams (abs concreteState abstractState : Expr) (params : Array Expr)
    (allowBinderReplacement : Bool)
    (rewriteBody : Std.HashMap FVarId (Expr × Array Nat) → MetaM Expr) : MetaM (Expr × Array Expr) :=
  go params.toList.zipIdx #[] {}
where
  -- Abstract consecutive unchanged binders together, as in mkFunctionWithSegments.
  go (remaining : List (Expr × Nat)) (binders : Array Expr)
      (decidableParams : Std.HashMap FVarId (Expr × Array Nat)) : MetaM (Expr × Array Expr) := do
    match remaining with
    | [] =>
      -- Start the equality check with the original argument at every position.
      return (← mkLambdaFVars binders (← rewriteBody decidableParams), params)
    | (x, i) :: rest =>
      let fv := x.fvarId!
      let decl ← fv.getDecl
      let pullback? ← if decl.binderInfo.isInstImplicit
        then pullbackDecidableParam? x
        else pure none
      let some (pullback, indicesWithTypeSa) := pullback?
        | return ← go rest (binders.push x) decidableParams
      withLocalDecl decl.userName decl.binderInfo (← inferType pullback) fun r => do
        let (b, checkArgs) ← go rest #[] (decidableParams.insert fv (r, indicesWithTypeSa))
        -- Wrap the rewritten tail in its outer binders. The test also sees references
        -- to `x` in later binder types because those binders are already in `b`.
        if allowBinderReplacement && b.containsFVar r.fvarId! && !b.containsFVar fv then
          -- Adapt the original argument to the new binder for the equality check.
          return (← mkLambdaFVars (binders.push r) b, checkArgs.set! i pullback)
        else
          -- Keep `x` and supply `r` through its adapter, such as `fun s => x (abs s)`.
          return (← mkLambdaFVars (binders.push x) (b.replaceFVar r pullback), checkArgs)
  /-- For an instance parameter `r : (a : Sa) → Decidable (P a)`, build `fun (s : Sc) => r (abs s)`.
  Record which arguments are states so that calls can also be rewritten when `r` takes
  other, possibly dependent, arguments. -/
  pullbackDecidableParam? (r : Expr) : MetaM (Option (Expr × Array Nat)) := do
    forallTelescopeReducing (← inferType r) fun args result => do
      unless result.isAppOf ``Decidable do return none
      let indicesWithTypeSa ← (Array.finRange args.size).filterMapM fun i => do
        let b ← isDefEq (← inferType args[i]) abstractState
        if b then return some i.val else return none
      -- Bind through the last state parameter. Partially applying `r` preserves the later binders.
      let some last := indicesWithTypeSa.back? | return none
      let prefixArgs := args.take (last + 1)
      let statePositions := Std.HashSet.ofArray indicesWithTypeSa
      -- Build an argument for the original `r` by applying `abs` at a state position.
      let actual (i : Nat) (x : Expr) := if statePositions.contains i then mkApp abs x else x
      let (_, decls) ← prefixArgs.foldlM (init := (#[], #[])) fun (fvars, decls) arg => do
        let decl ← arg.fvarId!.getDecl
        let typeFor : Array Expr → MetaM Expr :=
          if statePositions.contains fvars.size then fun _ => pure concreteState
          else if decl.type.hasFVar then
            -- `withLocalDecls` supplies the new locals corresponding to `fvars`.
            fun xs => pure (decl.type.replaceFVars fvars (xs.mapIdx actual))
          else fun _ => pure decl.type
        return (fvars.push arg, decls.push (decl.userName, decl.binderInfo, typeFor))
      withLocalDecls decls fun xs => do
        return some (← mkLambdaFVars xs (mkAppN r (xs.mapIdx actual)), indicesWithTypeSa)

/-- Reduce `(p.extracted …).val` to the call to `p.extracted.reindexed` stored in the rule.
Beta-reducing its arguments exposes `R (abs s)` when the caller forwards an instance as `fun a => R a`. -/
private def rewriteProcedureCalls (body : Expr) : MetaM Expr := do
  -- `rule.val` can appear as a call to `ConstrainedExtractResult.val` or, after unfolding
  -- that function, as an `Expr.proj` selecting field 0 of `rule`. We need to handle both cases.
  let isVal (e : Expr) := e.isConstOf ``MultiExtractor.ConstrainedExtractResult.val ||
    e matches .proj ``MultiExtractor.ConstrainedExtractResult 0 _
  if (body.find? isVal).isNone then return body
  Meta.transform body (pre := fun e => do
    let fn := e.getAppFn'
    unless isVal fn do return .continue
    let some proj ← (if fn.isProj then pure (some e) else unfoldDefinition? e) | return .continue
    -- Get `p.extracted …` as `rule`
    let .proj ``MultiExtractor.ConstrainedExtractResult 0 rule := proj.getAppFn' | return .continue
    let some name := rule.getAppFn'.constName? | return .continue
    let reindexedName := name ++ `reindexed
    unless (← getEnv).contains reindexedName do return .continue
    let some call ← project? rule 0 | return .continue
    unless call.isAppOf' reindexedName do return .continue
    return .visit (mkAppN (← Core.betaReduce call) proj.getAppArgs))

/-- Rewrite an application when each recorded state argument is `f s` and
`f` is definitionally equal to `abs`. -/
private def reindexDecidableApp? (abs : Expr) (decidableParams : Std.HashMap FVarId (Expr × Array Nat))
    (e : Expr) : MetaM (Option Expr) := do
  let some id := e.getAppFn.fvarId? | return none
  let some (r, states) := decidableParams[id]? | return none
  let mut args := e.getAppArgs
  for i in states do
    let some (.app f s) := args[i]?.map Expr.consumeMData | return none
    unless ← isDefEq f abs do return none
    args := args.set! i s
  return some (mkAppN r args)

@[term_elab parametricPostExtractionProcessStx]
def elabParametricPostExtractionProcess : TermElab := fun stx expectedType? => do
  let `(veil_parametric_post_extraction_process% $targetStx $absStx $t) := stx | throwUnsupportedSyntax
  let target ← ReindexTarget.ofSyntax targetStx
  let e ← elabExtractedTerm t expectedType?
  let abstractName ← resolveGlobalConstNoOverloadCore stateAbstractName
  let (readSimps, writeSimps?) := match target with
    | .procedureRule | .executable =>
      -- A parametric action or procedure reads and writes the state through its capabilities, so its
      -- field reads and writes only appear after extraction: `VeilMultiExecM.go_getLocal_bind` and
      -- `setField_eq_modifyGet` expose the module's abstraction and field update, which these rules
      -- specialize. A dispatcher or a transition system has no field accesses of its own, so no
      -- field `dsimp` follows its traversal.
      let fieldSimps := #[stateAbstractName, stateSetFieldName,
        ``Preprocessing.simpFieldRepresentationGet, ``Preprocessing.simpFieldRepresentationSetSingle, ``id]
      (fieldSimps, some fieldSimps)
    | .dispatcher | .transitionSystem => (#[``Preprocessing.simpFieldRepresentationGet, ``id], none)
  let owner? ← Term.getDeclName?
  lambdaTelescope e fun xs body => do
    let resultType ← whnf (← inferType body)
    -- A procedure rule keeps its type; its executable code goes into `p.extracted.reindexed`.
    let reindexed? ← match target with
      | .procedureRule =>
        let .const ``MultiExtractor.ConstrainedExtractResult levels := resultType.getAppFn
          | throwError "veil_parametric_post_extraction_process%: expected a procedure rule to return a \
              `ConstrainedExtractResult`, but it returns{indentExpr resultType}"
        let some owner := owner?
          | throwError "veil_parametric_post_extraction_process%: a procedure rule must be elaborated \
              in its definition, to name `.reindexed` after it"
        pure (some (owner ++ `reindexed, levels))
      | .executable | .dispatcher | .transitionSystem => pure none
    let value ← if reindexed?.isSome
      -- Extract the executable field `body.val` directly if `body` reduces to a
      -- constructor. Otherwise, build the projection.
      then pure ((← project? body 0).getD (mkProj ``MultiExtractor.ConstrainedExtractResult 0 body))    -- usually the fallback will not be triggered
      else pure body
    let value ← rewriteProcedureCalls value

    -- `abstractName` names the declaration. `abs` is the function with the concrete field representation supplied.
    let abs ← instantiateMVars (← withSynthesize <| elabTerm absStx none)
    let .forallE _ concrete abstractState _ ← whnf (← inferType abs) | throwFunctionExpected abs
    let (result, _checkArgs) ← bindReindexedDecidableParams abs concrete abstractState xs
      (allowBinderReplacement := !(target matches .procedureRule)) fun decidableParams => do
        -- Rewrite decisions while their state arguments still have the form `abs s`.
        -- Specialize individual reads in the same traversal, selecting the field before
        -- the next dsimp can unfold all the fields of the abstract state.
        let value ← specializeAbstractReads abstractName readSimps value
          (reindexDecidableApp? abs decidableParams)
        let value ← match writeSimps? with
          | none => pure value
          | some simps => do
            -- Run the field rules in the second post-extraction dsimp. The first dsimp
            -- can re-enter the same code with fresh locals as it takes the extraction
            -- result apart, causing cache misses and repeated specialization.
            -- Here each write is specialized for its update pattern, and abstractions
            -- used as whole states are unfolded. An individual field's getter uses id.
            let res ← Veil.Simp.dsimp simps { zeta := false, failIfUnchanged := false } value
            pure res.expr
        let some (reindexedName, levels) := reindexed? | return value
        -- The extraction rule `p.extracted` takes the abstract-state parameter `R`. A caller
        -- that has reindexed its own parameter needs to pass `Rχ` directly. Give the executable
        -- body a separate name, `p.extracted.reindexed`, so callers can do that. The rule itself
        -- passes `fun s => R (abs s)` to the same definition and keeps its original proof.
        let call ← mkAuxDefinitionFor reindexedName value
        let ctor := Lean.mkConst ``MultiExtractor.ConstrainedExtractResult.mk levels
        let proof := mkProj ``MultiExtractor.ConstrainedExtractResult 1 body
        return mkApp2 (mkAppN ctor resultType.getAppArgs) call proof
    /-
    -- Compare at the original parameters, passing `fun s => R (abs s)` for each new `Rχ`.
    unless ← withTransparency .all <| isDefEq body (result.beta checkArgs) do
      throwError "veil_parametric_post_extraction_process%: the result with the original instances \
        is not definitionally equal to the input"
    -/
    -- The model checker supplies the instance parameters of a transition system. Unfold the
    -- abstraction in their types, so that the instances it synthesizes read the fields through
    -- `FieldRepresentation.get`, which `veil_dsimp_field_reads%` specializes.
    if target matches .transitionSystem then
      return (← Veil.Simp.dsimp #[stateAbstractName]
        { zeta := false, iota := false, failIfUnchanged := false } result).expr
    return result

end ReindexingForDecidableInstances

open Tactic in
/--
Run Loom's extraction tactic, but turn leftover generated proof goals into a
short Veil-facing diagnostic. In particular, this avoids Lean's noisy
"could not synthesize default value" report when a `let x :| p` ranges over a
type that cannot be enumerated.
-/
scoped elab "veil_extract_list_tactic" : tactic => do
  let tac ←
    if veil.extract.shareValueLets.get (← getOptions)
    then `(tactic| extract_list_step +$(mkIdent `shareValueLets))
    else `(tactic| extract_list_step -$(mkIdent `shareValueLets))
  evalTactic (← `(tactic|
    repeat' (intros; first | $tac:tactic | (split <;> try dsimp))))
  unless (← getUnsolvedGoals).isEmpty do
    throwError
      "could not extract executable choices for a nondeterministic pick.\n\n\
      A `let x :| p` choice must have finitely enumerable candidates. \
      Provide a `Veil.Enumeration`/`MultiExtractor.Candidates` instance for \
      the picked type, or use a finite/enumerated type instead of an infinite \
      type such as `Nat`."

section Extraction

variable [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m]
  (injectedBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) (extraDsimpsForSpecialize : TSyntaxArray `ident)
  -- `intoMonadicActions`: directly extract into `VeilMultiExecM` or `ConstrainedExtractResult`
  (κ : TSyntax `term) (useWeak intoMonadicActions : Bool)

/-- Build the term that specializes and extracts `actName` at `allArgs`.

1. Fully apply the declaration and unfold it with `delta%`.
2. Simplify the body with `veil_dsimp% +instances`, using the field read and write rules,
   `VeilM.returnUnit`, `id`, and `extraDsimpsForSpecialize`. The extra rules come from
   `#extract … dsimp_with […]`. The `#extract!` generated by `runGenExtractCommand`
   omits this clause, so the extra list is empty on that path.
3. Simplify the types of local `Decidable` instances and run extraction. With
   `intoMonadicActions`, use `extractList` or `extractPartialList` to get a
   `VeilMultiExecM … Unit`. Otherwise, build a `ConstrainedExtractResult` indexed
   by the original declaration application so callers can match the extraction rule.
4. Run `veil_dsimp%` with `extractSimps`. The `multiExtractSimp` rules expose the
   executable code, including the abstract state projections and field updates
   generated from the capabilities of a parametric declaration.

For parametric procedures and actions, the caller continues with
`veil_parametric_post_extraction_process%` under the instance binders.

5. Rewrite procedure calls (`rewriteProcedureCalls`), then reindex `Decidable` applications and specialize
   field reads in a single traversal of the executable body. A read unfolds
   `State.__veil_abstract` to select one field, then specializes and caches its getter.
6. Run a separate `dsimp` with the field rules to specialize writes and unfold
   abstractions used as whole states. This runs after step 4 has finished taking the
   extraction result apart and before the executable body is registered. -/
def specializeAndExtractCore
  (actName : Name) (allArgs : Array Term) : m Term := do
  -- Fully applied such that this term should have type `VeilM ..`
  let fullyAppliedAction ← `(@$(mkIdent actName) $allArgs*)
  let actionBody ← simplifyActionAfterSpecialization fullyAppliedAction
  buildExtractBody actionBody fullyAppliedAction
where
 simplifyActionAfterSpecialization (fullyAppliedAction : Term) : m Term := do
  let extraDsimpsForSpecialize := extraDsimpsForSpecialize.push <| Lean.mkIdent ``id
  -- `+instances`: the `Decidable` instances synthesized inside the action (e.g.
  -- for `require` on a ghost relation) read fields too
  `(veil_dsimp% -$(mkIdent `zeta) -$(mkIdent `failIfUnchanged) +$(mkIdent `instances)
    [$(mkIdent ``Preprocessing.simpFieldRepresentationSetSingle),
    $(mkIdent ``Preprocessing.simpFieldRepresentationGet),
    $(mkIdent `Veil.VeilM.returnUnit),
    $[$extraDsimpsForSpecialize:ident],*]
    (delta% $fullyAppliedAction))
 buildExtractBody (body bodyBeforeSimp : Term) : m Term := do
  let multiExecMonadType ← `(term| $(mkIdent ``VeilMultiExecM) ($κ) ExId $environmentTheory $environmentState)
  let extractor := mkIdent <| (if useWeak then ``MultiExtractor.NonDetT.extractPartialList else ``MultiExtractor.NonDetT.extractList)
  -- HACK: when not `intoMonadicActions`, `targetType` is actually partial
  let targetType ← if intoMonadicActions then `($multiExecMonadType Unit)
    else
      let tmp ← if useWeak
        then `(term| $(mkIdent ``MultiExtractor.findOfPartialCandidates) _)
        else `(term| $(mkIdent ``MultiExtractor.findOfCandidates) _)
      `(term| $(mkIdent ``MultiExtractor.ConstrainedExtractResult) ($κ) _ ($multiExecMonadType) ($tmp))
  let extractSimps : Array Ident :=
    #[`multiExtractSimp, ``instMonadLiftT,
      -- NOTE: The following are added to work around a bug (?) fixed in Lean v4.27.0-rc1
      ``id, ``inferInstance, ``«inferInstanceAs», instFieldRepresentationName].map Lean.mkIdent
  let extractSimps := if intoMonadicActions then extractSimps.push extractor else extractSimps
  -- Give the computational `by` block a type before running its tactics. Public
  -- definitions in the module system postpone tactics whose goal still has metavariables.
  let extractedBody ← if intoMonadicActions then
      `((by
          veil_dsimp_decidable_instances_before_extraction
          exact $extractor ($κ) _ _ ($body) (h := by veil_extract_list_tactic) : $targetType))
    -- Use the first `show` to have more concise type information that can be
    -- registered to the discrimination tree.
    else `(show $targetType ($bodyBeforeSimp) from by
      veil_dsimp_decidable_instances_before_extraction
      exact (show $targetType ($body) by veil_extract_list_tactic))
  `((veil_dsimp% -$(mkIdent `zeta) -$(mkIdent `failIfUnchanged) [$[$extractSimps:ident],*]
    ($extractedBody)))

def specializeAndExtractSingle (mod : Module) (pi : ProcedureInfo) (extractedName : Name := toExtractedName pi.name)
  (attrs : Array (TSyntax ``Lean.Parser.Term.attrInstance) := #[])
  (toExtract : Name := pi.name) (borrowArgs : Bool := false) : CommandElabM SpecializedTerm := do
  let (baseParams, extraParams, actualParams) ← mod.declarationSplitParams pi.name (.procedure pi)
  let restArgs ← (extraParams ++ actualParams).mapM (·.arg)
  let parametric := mod.isParametricProcedure pi.name
  -- The internal mode of a parametric action is generic in the monad: instantiate it.
  let allArgs ← if toExtract == pi.name && parametric
    then pure ((← mod.parametricInstantiationArgsStx .internal) ++ restArgs)
    else pure ((← baseParams.mapM (·.arg)) ++ restArgs)
  let extractBody ← specializeAndExtractCore extraDsimpsForSpecialize κ useWeak intoMonadicActions toExtract allArgs
  -- `@&` on the binders of a lambda is honored by the compiler and survives
  -- specialization; see `specializeAndExtractExternalActions` for why actions borrow.
  let extractBody ← if borrowArgs then
      let rd := mkIdent `__veil_rd
      let st := mkIdent `__veil_st
      `(fun ($rd : @& $environmentTheory) ($st : @& $environmentState) => ($extractBody) $rd $st)
    else pure extractBody
  -- `intoMonadicActions` extracts an action or the initializer into executable code,
  -- and a procedure into its extraction rule.
  let target : ReindexTarget := if intoMonadicActions then .executable else .procedureRule
  let defBody ← buildingTermWithDefaultχSpecialized baseParams (extraParams ++ actualParams) injectedBinders extractBody mod
    target (reindex := parametric)
  let cmd ← if attrs.isEmpty
    then `(command| def $(mkIdent extractedName):ident := $(defBody.body):term)
    else `(command| @[$[$attrs],*] def $(mkIdent extractedName):ident := $(defBody.body):term)
  elabVeilCommand cmd
  return defBody

-- NOTE: We only add `multiextracted` and `multiExtractSimp` attributes to
-- procedures. Ideally, we also need to add them to the internal mode
-- actions, but actions are not usually called in the internal mode,
-- and extracting them would double the time spent in extraction.

def specializeAndExtractInitializer (mod : Module) : CommandElabM Unit := do
  discard <| specializeAndExtractSingle injectedBinders extraDsimpsForSpecialize κ useWeak true mod ProcedureInfo.initializer (toExtName initializerName |> toExtractedName)

def specializeAndExtractInternalMode (mod : Module) : CommandElabM Unit := do
  let procs := mod.procedures.filter fun p => match p.info with | .procedure _ => true | _ => false
  for ps in procs do
    let attr1 ← `(Parser.Term.attrInstance| $(mkIdent `multiextracted):ident )
    -- let attr2 ← `(Parser.Term.attrInstance| multiExtractSimp ↓)
    discard <| specializeAndExtractSingle injectedBinders extraDsimpsForSpecialize κ useWeak false mod ps.info (attrs := #[attr1/-, attr2 -/])

/-- Extract each action into its own definition, returning them in `mod.actions`
order so the dispatcher can call each one the way its binders require.

With `borrowArgs` (the default; `#gen_executable -borrowArgs` turns it off), the
actions take the theory and the state borrowed. If owned and the
state dies at the first `require` (all its fields are projected before it), then
the compiler resets it there to reuse its memory for the successor. However, that only
pays off when the state is exclusive, and here it never is: every caller goes
through `tr`, which applies every label's action to the same state and keeps it
(the model checker's frontier, the simulator's trace, `recoverTrace`), and in
the parallel search the state is multi-threaded, which is never exclusive. On a
shared state the reset costs an `inc` per field and a `dec` of the state before
the guard, and a `dec` per field when the guard fails.

The cost of borrowing: a caller that hands over its last reference to the state
gets no in-place update; the successor copies every field it changes (an
`Array.set!` copies the array). If a caller that passes its last reference to
the state is ever added, extract the actions a second time without `borrowArgs`
(owned) for it, and keep the borrowed ones for `NextAct`. The borrowed ones must
stay separate extractions under `@&` binders: a wrapper
`fun (st : @& State) => ownedAction st` costs an `inc` of `st` to pass it,
and the owned action still resets it. -/
def specializeAndExtractExternalActions (mod : Module) (borrowArgs : Bool := true) :
    CommandElabM (Array SpecializedTerm) :=
  mod.actions.mapM fun a => do
    let pi := a.info
    let extName := toExtName pi.name
    specializeAndExtractSingle injectedBinders extraDsimpsForSpecialize κ useWeak true mod pi
      (extractedName := toExtractedName extName) (toExtract := extName) (borrowArgs := borrowArgs)

/-- Extract each action into its own definition and assemble `NextAct` as a
dispatcher over them.

Keeping every action in one definition made compilation superlinear in the
number of actions: LCNF's `simp` re-traverses the whole declaration on each of
its fixpoint iterations, and its cost per node grows with the declaration's
size. One definition per action turns that back into a sum of independent
costs. It also stops `#extract` from re-elaborating an action's body inside
`NextAct` after having already extracted it. -/
def specializeAndExtractActions (mod : Module) (extractedActions : Array SpecializedTerm) : CommandElabM Unit := do
  let lIdent := mkIdent `l
  let labelT ← mod.labelTypeStx
  let alts ← (mod.actions.zip extractedActions).mapM fun (a, extracted) => do
    let pi := a.info
    let (_, actualParams) ← mod.declarationAllParams pi.name (.procedure pi)
    let call ← extracted.callSyntax (mkIdent (toExtractedName (toExtName pi.name)))
    let args ← actualParams.mapM (·.arg)
    mkFunSyntax args call
  let finalBody ← do
    let multiExecType ← `(term| $(mkIdent ``VeilMultiExecM) ($κ) ExId $environmentTheory $environmentState $(mkIdent ``Unit))
    -- Need this annotation to avoid the `failed to elaborate eliminator, expected type is not available` error
    `(fun ($lIdent : $labelT) => (($lIdent.$(mkIdent `casesOn) $alts*) : $multiExecType))
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)
  let defBody ← buildingTermWithDefaultχSpecialized baseParams extraParams injectedBinders finalBody mod .dispatcher
  let extractedName := toExtractedName assembledNextActName
  elabVeilCommand <| ←  `(command| def $(mkIdent extractedName):ident := $(defBody.body):term)

def specializeAndExtract (cfg : ExecutableConfig) : CommandElabM Unit := do
  let mod ← getCurrentModule
  specializeAndExtractInternalMode injectedBinders extraDsimpsForSpecialize κ useWeak mod
  -- The initializer can call a procedure too.
  specializeAndExtractInitializer injectedBinders extraDsimpsForSpecialize κ useWeak mod
  let extractedActions ← specializeAndExtractExternalActions injectedBinders extraDsimpsForSpecialize κ useWeak mod
    (borrowArgs := cfg.borrowArgs)
  specializeAndExtractActions injectedBinders κ mod extractedActions

-- The options go before `log_entry_being`: after its `term`, `(borrowArgs := false)` would parse
-- as a named argument of that term.
syntax (name := specializeAndExtractCmdStx) "#extract" ("!")? Parser.Tactic.optConfig "log_entry_being" term
  ("dsimp_with " "[" ident,* "]")? (injectBindersStx)? : command

elab_rules : command
  | `(#extract $[!%$notUseWeakSign]? $cfg log_entry_being $logelem:term $[dsimp_with [$[$extraDsimps:ident],*]]? $[injection_begin $injectedBinders:bracketedBinder* injection_end]?) => do
    let extraDsimps := extraDsimps.getD #[]
    let injectedBinders := injectedBinders.getD #[]
    specializeAndExtract injectedBinders extraDsimps logelem notUseWeakSign.isNone (← elabExecutableConfig cfg)

private def bindersToInjectForExecution [AddMessageContext m] [MonadOptions m] [MonadTrace m] [MonadEnv m]
    (mod : Veil.Module) : m (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) := do
  let repConfigs ← resolveConcreteRepConfigs mod._concreteRepConfig
  /- NOTE: Assume `Display` of every sort, as `Repr` is, for the pick log (`Choice`). Extraction works on
      the generic module, where a sort is still a parameter: without this binder, `Display` of a
      sort would resolve to `displayOfRepr` here, and a picked value would show by its `Repr`, e.g.
      `Std.ExtTreeSet.ofList [0, 1]` instead of `{0, 1}`. But `Repr` is still needed: a tuple, an
      `Option` or a `@[veil_decl]` type of sorts shows by its `Repr`, which uses the `Repr` of the
      sorts; without that binder, `reprOfUnrepresentable` would fill it in silently, e.g.
      `(<unrepresentable>, some <unrepresentable>)`. -/
  let binders ← mod.assumeInstArgsWithConcreteRepConfig mod.mutableComponents repConfigs
    ConcreteRepConfig.domainLawfulFieldRepInstances ConcreteRepConfig.codomainLawfulFieldRepInstances
    #[``Repr, ``Display, ``Enumeration] #[``Inhabited, ``DecidableEq] false
  -- Whether picks are logged is up to the caller: the model checker searches with the log off,
  -- and recovers traces with it on
  return binders.push (← `(bracketedBinder| [$(mkCIdent ``LogSwitch)]))

def runGenExtractCommand (mod : Veil.Module) (cfg : ExecutableConfig := {}) : CommandElabM Unit := do
  let binders ← bindersToInjectForExecution mod
  let cfgStx ← `(Lean.Parser.Tactic.optConfig|
    ($(mkIdent `borrowArgs):ident := $(mkIdent (if cfg.borrowArgs then ``true else ``false))))
  let execListCmd ← `(command |
    attribute [local dsimpFieldRepresentationGet, local dsimpFieldRepresentationSet] $instEnumerationForIteratedProd in
    #extract! $cfgStx log_entry_being $(mkIdent ``Veil.Choice)
    injection_begin
      $[$binders]*
    injection_end)
  elabVeilCommand execListCmd

end Extraction
end FrontendExtraction

@[expose] section RuntimeExtraction

section VeilSpecificExtractionUtils

open MultiExtractor

instance (priority := high) {α : Type u} {p : α → Prop} [Veil.Enumeration α] [DecidablePred p] : MultiExtractor.Candidates p where
  find := fun _ => Veil.Enumeration.allValues |>.filter p
  find_iff := by simp ; grind

instance (priority := high + 100) {α : Type u} {p : α → Prop} [inst : Veil.Enumeration {a : α // p a }] : MultiExtractor.Candidates p where
  find := fun _ => inst.allValues.unattach
  find_iff := by simp ; grind

instance (priority := high + 200) {α : Type u} [Veil.Enumeration α] : MultiExtractor.Candidates (fun (_ : α) => True) where
  find := fun _ => Veil.Enumeration.allValues
  find_iff := by simp ; grind

instance (priority := high) {α : Type u} (a : α) : Veil.Enumeration {x : α // Veil.eqWithoutSubst x a} where
  allValues := [⟨a, rfl⟩]
  complete := by rintro ⟨x, h⟩ ; simp [Veil.eqWithoutSubst] at h ; simp [h]

set_option checkBinderAnnotations false in
/-- Picks are logged as `Choice`s: each candidate as its `Display` shows it, under the name of what
the pick is bound to. Under a `LogSwitch`, the `Display` is computed only when the switch is on. -/
instance {p : α → Prop} [inst : c p] [Display α] : ExtCandidates c Choice p where
  core := inst
  rep a := { value := Display.display a }

instance : NamedRep Choice where
  withName n ch := { ch with name := some n }

/- The rules below take the log instance as a parameter, as Loom's do, rather than fixing the one
   found here: extraction for the model checker uses the one under a `LogSwitch` (`Definitions.lean`),
   and Loom's lifted instance applies only where there is no switch. They also take the type of log
   entries, which is `Choice` for Veil's actions (`runGenExtractCommand`). -/

section

variable {κ ρ σ : Type} [inst4 : MonadPersistentLog κ (VeilMultiExecM κ ExId ρ σ)]

def ConstrainedExtractResult.pickSuchThat_VeilM (p : τ → Prop) [∀ x, Decidable (p x)] {name : Option String} [instec : ExtCandidates Candidates κ p] [NamedRep κ] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ ExId ρ σ)
  (findOfCandidates _) (VeilM.pickSuchThat τ p name) := ConstrainedExtractResult.pickList _ _ _ _ p (instec := instec)

def ConstrainedExtractResult.assume_VeilM {m} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ ExId ρ σ)
  (findOfCandidates _) (@VeilM.assume (VeilExecM m ρ σ) p decp) := ConstrainedExtractResult.assume _ _ _ _ p (decp := decp)

-- The mode `m` of `require` selects `assert` or `assume`.
-- The source monad `VeilExecM m' ρ σ` has a phantom mode index, so `m'` can differ from `m`.
def ConstrainedExtractResult.require_VeilM {m m' : Mode} {ex} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m' ρ σ) (VeilMultiExecM κ ExId ρ σ)
  (findOfCandidates _) (@VeilM.require m ρ σ p decp ex) :=
  match m with
  | .external => ConstrainedExtractResult.assume_VeilM (m := m') p (decp := decp)
  | .internal => ConstrainedExtractResult.liftM _ _ _ _ (@VeilExecM.assert m' ρ σ p decp ex)

def ConstrainedExtractResult.pickSubtype_VeilM (p : τ → Prop) [∀ x, Decidable (p x)]
    {name : Option String} [instec : ExtCandidates Candidates κ p] [NamedRep κ] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ ExId ρ σ)
  (findOfCandidates _) (VeilM.pickSubtype τ p name) :=
  ConstrainedExtractResult.pickSubtype _ _ _ p (instec := instec.named name)

def ConstrainedExtractResult.assumeSubtype_VeilM {m} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m ρ σ) (VeilMultiExecM κ ExId ρ σ)
  (findOfCandidates _) (@VeilM.assumeSubtype (VeilExecM m ρ σ) p decp) :=
  ConstrainedExtractResult.assumeSubtype _ _ _ _ p (decp := decp)

/-- As `require_VeilM`: the mode of the `require` and the index of the monad are independent. -/
def ConstrainedExtractResult.requireSubtype_VeilM {m m' : Mode} {ex} (p : Prop) [decp : Decidable p] :
  ConstrainedExtractResult κ (VeilExecM m' ρ σ) (VeilMultiExecM κ ExId ρ σ)
  (findOfCandidates _) (@VeilM.requireSubtype m ρ σ p decp ex) :=
  match m with
  | .external => ConstrainedExtractResult.assumeSubtype_VeilM (m := m') p (decp := decp)
  | .internal => ConstrainedExtractResult.liftM _ _ _ _ (@VeilExecM.assertSubtype m' ρ σ p decp ex)

end

/-- The computation without results: the empty choice. -/
@[inline]
def TsilT.empty {m : Type u → Type v} {α : Type u} : TsilT m α := []

/-- The failure branch of `assume` and `require` as extraction produces it
(`ConstrainedExtractResult.assume`) is the empty `TsilT` computation, lifted. If it's in the form
`MonadFlatMap'.op []`, the compiler cannot see that the branch has no results, since `op`
maps over the list at every layer of the monad; so the bind that follows, together with the
rest of the action, stays compiled into the most common path of the model checker. -/
@[multiExtractSimp] theorem VeilMultiExecM.op_nil :
    (MonadFlatMap'.op ([] : List (VeilMultiExecM κ ε ρ σ α)) : VeilMultiExecM κ ε ρ σ α)
      = liftM (TsilT.empty : TsilT (PeDivM (List κ)) α) := rfl

/-! ### Pre-simplified continuation-facing primitives

Extraction leaves an action as a chain of `bind`s in `VeilMultiExecM`, one per statement. For the
deterministic ones (`get`, `read`, `modifyGet`, `pure`, a pick candidate's `log; pure`), the rules
below rewrite the `bind` into a definitionally equal form that applies the continuation directly,
e.g. `go get >>= k` into `getThen k`. They are `rfl` thanks to the `LogMonoid.isEmpty` fast path
in Loom's `bind`.

The compiler does not get there by itself: `cse` runs before `simp` and merges all the
`MonadFlatMapGo.go … get` of an action into one local function, which is never inlined (used
several times, larger than `compiler.small`), so every read, used or not, costs a closure call,
five allocations and `match`es on the result list, log, `DivM` and `Except`. Hence one rule per
primitive: the generic `go x >>= k = fun r s => match x r s with …` is `rfl` too, but keeps `x`
for `cse` to share.

`getThen` and the like are not unfolded in the term: `simp` would beta-reduce the over-applied `k`
with `betaRev (useZeta := true)`, inlining a `let`-bound join point at its head once per jump, the
growth `ConstrainedExtractResult.joinPoint` exists to prevent. The compiler unfolds them in ANF,
where beta does not duplicate.

The `IsSubStateOf` and `IsSubReaderOf` assumptions are those of the actions themselves: their
`get`, `read` and `modifyGet` are elaborated through Veil's sub-state and sub-reader instances
(`SubState.lean`), `dsimp` matches the left-hand sides syntactically, and `getFrom`, `setIn` and
`readFrom` come from the same classes. `VeilExecM` fixes its exception type to `ExId`, so the
`go` rules do too. -/

section PreSimplifiedContinuationFacingPrimitives

namespace VeilMultiExecM

variable {κ ε ρ σ τ ρ' α β : Type} {mode : Mode}

/-- `go get >>= k`, run directly: the continuation receives the current sub-state. -/
@[always_inline, inline]
def getThen [IsSubStateOf τ σ] (k : τ → VeilMultiExecM κ ε ρ σ α) :
    VeilMultiExecM κ ε ρ σ α :=
  fun r s => k (getFrom s) r s

/-- `go read >>= k`, run directly: the continuation receives the theory. -/
@[always_inline, inline]
def readThen [IsSubReaderOf ρ' ρ] (k : ρ' → VeilMultiExecM κ ε ρ σ α) :
    VeilMultiExecM κ ε ρ σ α :=
  fun r s => k (readFrom r) r s

/-- `go (modifyGet f) >>= k`, run directly: the continuation runs on the updated state. -/
@[always_inline, inline]
def modifyGetThen [IsSubStateOf τ σ] (f : τ → β × τ)
    (k : β → VeilMultiExecM κ ε ρ σ α) : VeilMultiExecM κ ε ρ σ α :=
  fun r s => match f (getFrom s) with
    | (a, x') => k a r (setIn x' s)

@[multiExtractSimp] theorem go_get_bind [IsSubStateOf τ σ]
    (k : τ → VeilMultiExecM κ ExId ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ ExId ρ σ)
        (MonadStateOf.get : VeilExecM mode ρ σ τ) >>= k)
      = getThen k := rfl

@[multiExtractSimp] theorem go_read_bind [IsSubReaderOf ρ' ρ]
    (k : ρ' → VeilMultiExecM κ ExId ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ ExId ρ σ)
        (MonadReader.read : VeilExecM mode ρ σ ρ') >>= k)
      = readThen k := rfl

@[multiExtractSimp] theorem go_modifyGet_bind [IsSubStateOf τ σ]
    (f : τ → β × τ) (k : β → VeilMultiExecM κ ExId ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ ExId ρ σ)
        (MonadState.modifyGet f : VeilExecM mode ρ σ β) >>= k)
      = modifyGetThen f k := rfl

/-- `go getLocal >>= k` for the canonical state a parametric action reads
(`VeilExecM.monadLocal`): the continuation receives the abstraction of the current sub-state.
Extraction then unfolds the abstraction, a plain constructor, so that the fields the continuation
projects become reads through their representations, as on the concrete path. -/
@[multiExtractSimp] theorem go_getLocal_bind {Sa : Type} [IsSubStateOf τ σ] (abs : τ → Sa)
    (k : Sa → VeilMultiExecM κ ExId ρ σ α) :
    (MonadFlatMapGo.go (m := VeilExecM mode ρ σ) (n := VeilMultiExecM κ ExId ρ σ)
        (@MonadLocal.getLocal Sa _ (VeilExecM.monadLocal abs)) >>= k)
      = getThen fun s => k (abs s) := rfl

/-- A state read whose result is unused (the frontend reopens the state after every statement)
is no read at all. The pattern `fun _ => k` only unifies with a continuation that does not
depend on its binder. -/
@[multiExtractSimp] theorem getThen_const [IsSubStateOf τ σ]
    (k : VeilMultiExecM κ ε ρ σ α) : getThen (τ := τ) (fun _ => k) = k := rfl

@[multiExtractSimp] theorem readThen_const [IsSubReaderOf ρ' ρ]
    (k : VeilMultiExecM κ ε ρ σ α) : readThen (ρ' := ρ') (fun _ => k) = k := rfl

-- Using `let` to avoid duplicating the expression in `k`
@[multiExtractSimp] theorem pure_bind (x : β) (k : β → VeilMultiExecM κ ε ρ σ α) :
    ((pure x : VeilMultiExecM κ ε ρ σ β) >>= k) = (let y := x ; k y) := rfl

/-- A pick's per-candidate computation: log the candidate, then return it.

Only for Loom's log instance, which always logs. Under a `LogSwitch` the log is
`if sw.enabled then [w] else []`: whether it is empty depends on the switch, which is unknown
here, so the `bind` does not reduce and there is no `rfl` form. The `bind` then stays in the
extracted term, and the compiler inlines it: what it compiles to is the result above with the
switch tested at run time, `[(if sw.enabled then [w] else [], DivM.res (Except.ok x, s))]`, with
`w` only computed when the switch is on. -/
@[multiExtractSimp] theorem log_bind_pure (w : κ) (x : β) :
    ((MonadPersistentLog.log w : VeilMultiExecM κ ε ρ σ PUnit) >>= fun _ => pure x)
      = fun _ s => [([w], DivM.res (Except.ok x, s))] := rfl

end VeilMultiExecM

/-! The other statements of a parametric action at `VeilExecM` (`Semantics/Capabilities.lean`), as
the concrete path makes them: a field write is a `modifyGet` of the module's sub-state, which
`VeilMultiExecM.go_modifyGet_bind` then applies directly, and an assertion is `VeilExecM.assert`. -/

section ParametricStatements

variable {ρ σ τ L : Type} {mode : Mode} {Dom : L → List Type} {Cod : L → Type}

@[multiExtractSimp] theorem setField_eq_modifyGet [IsSubStateOf τ σ]
    (set : (f : L) → FieldUpdatePat (Dom f) → CanonicalField (Dom f) (Cod f) → τ → τ)
    (f : L) (pat : FieldUpdatePat (Dom f)) (v : CanonicalField (Dom f) (Cod f)) :
    @MonadFields.setField L Dom Cod (VeilExecM mode ρ σ) (VeilExecM.monadFields set) f pat v
      = MonadState.modifyGet fun s =>
        -- NOTE: The `have` binds the updated state before the result pair. In
        -- `(PUnit.unit, set f pat v s)`, LCNF binds the unit first. If the update branches
        -- inside another branch, the unit can become a join point parameter, so
        -- `Except.ok` is allocated on each successful transition. Binding the state
        -- first lets the compiler reuse a shared `Except.ok ()` constant.
        have s' := set f pat v s; (PUnit.unit, s') := rfl

@[multiExtractSimp] theorem assert_eq (p : Prop) [Decidable p] (ex : ExId) :
    @MonadAssert.assert (VeilExecM mode ρ σ) instMonadAssertVeilExecM p _ ex = VeilExecM.assert p ex :=
  rfl

@[multiExtractSimp] theorem assertSubtype_eq (p : Prop) [Decidable p] (ex : ExId) :
    @MonadAssert.assertSubtype (VeilExecM mode ρ σ) instMonadAssertVeilExecM p _ ex =
      VeilExecM.assertSubtype p ex :=
  rfl

end ParametricStatements

end PreSimplifiedContinuationFacingPrimitives

/-! ### Binds of picks and the trailing `pure ()`

Two binds survive the rewrites above, because their left-hand side has no statically known
results: a pick followed by its continuation, and the `pure ()` that `VeilM.returnUnit` puts
after every action. Loom's generic rule would extract a pick as `MonadFlatMap'.op` over one
computation per candidate, and the `bind` after it would collect their results into a list,
then take it apart again with a runtime `match` on its length; the trailing bind would then run
over the whole action's results once more. Loom's rules for these two shapes avoid both:

- A pick followed by `f` (`ConstrainedExtractResult.pickList_bind`, `pick_bind`) becomes
  `MonadFlatMap'.opMap candidates fun x => log (rep x) >>= fun _ => f' x`. On `VeilMultiExecM`,
  `opMap` passes the theory and the state down to `TsilT`, where it is one `List.flatMap` over
  the candidates, and each candidate's `bind` compiles to prefixing its log entry to the
  results of `f' x` (of which there are none, most often, when a `require` fails), or to nothing
  when the log is off (`LogSwitch`).
- `act >>= fun _ => pure ()` becomes `act'` itself (`bind_pure_unit`).

They are registered with a high priority (below), so that `extract_list_use_extracted` tries
them before the generic `bind`, which matches the same goals. -/

section PicksAndTrailingPure

variable {κ ρ σ τ β : Type} {mode : Mode} [inst4 : MonadPersistentLog κ (VeilMultiExecM κ ExId ρ σ)]

open MultiExtractor

/-- `ConstrainedExtractResult.pickList_bind` for `VeilM.pickSuchThat`, which the discrimination
tree does not see through (see `pickSuchThat_VeilM`). -/
def ConstrainedExtractResult.pickSuchThat_bind_VeilM (p : τ → Prop) [∀ x, Decidable (p x)]
    {name : Option String}
    [instec : ExtCandidates Candidates κ p] [NamedRep κ] {f : τ → VeilM mode ρ σ β}
    (hf : ∀ x, ConstrainedExtractResult κ (VeilExecM mode ρ σ)
      (VeilMultiExecM κ ExId ρ σ) (findOfCandidates _) (f x)) :
    ConstrainedExtractResult κ (VeilExecM mode ρ σ) (VeilMultiExecM κ ExId ρ σ)
      (findOfCandidates _) (VeilM.pickSuchThat τ p name >>= f) :=
  ConstrainedExtractResult.pickList_bind _ _ _ _ p (instec := instec) hf

/-- `ConstrainedExtractResult.pickSubtype_bind` for `VeilM.pickSubtype`, which the discrimination
tree does not see through either. -/
def ConstrainedExtractResult.pickSubtype_bind_VeilM (p : τ → Prop) [∀ x, Decidable (p x)]
    {name : Option String} [instec : ExtCandidates Candidates κ p] [NamedRep κ]
    {f : {x // p x} → VeilM mode ρ σ β}
    (hf : ∀ x, ConstrainedExtractResult κ (VeilExecM mode ρ σ)
      (VeilMultiExecM κ ExId ρ σ) (findOfCandidates _) (f x)) :
    ConstrainedExtractResult κ (VeilExecM mode ρ σ) (VeilMultiExecM κ ExId ρ σ)
      (findOfCandidates _) (VeilM.pickSubtype τ p name >>= f) :=
  ConstrainedExtractResult.pickSubtype_bind _ _ _ p (instec := instec.named name) hf

end PicksAndTrailingPure

end VeilSpecificExtractionUtils

open MultiExtractor in
attribute [multiextracted] ConstrainedExtractResult.pure
  ConstrainedExtractResult.bind
  ConstrainedExtractResult.filterAuxM
  ConstrainedExtractResult.pick
  -- ConstrainedExtractResult.assume  -- This will be handled with a tactic
  -- ConstrainedExtractResult.pickList
  ConstrainedExtractResult.liftM ConstrainedExtractResult.ite
  ConstrainedExtractResult.pickSuchThat_VeilM
  ConstrainedExtractResult.assume_VeilM
  ConstrainedExtractResult.require_VeilM
  ConstrainedExtractResult.dite
  ConstrainedExtractResult.pickSubtype_VeilM
  ConstrainedExtractResult.assumeSubtype_VeilM
  ConstrainedExtractResult.requireSubtype_VeilM

open MultiExtractor in
/- These match goals that `ConstrainedExtractResult.bind` matches too, and must be tried first.
   The key of `bind_pure_unit` has the continuation as a lambda, which the discrimination tree
   does not index, so it is tried (and fails to unify) on the other binds of `PUnit` as well. -/
attribute [multiextracted high] ConstrainedExtractResult.bind_pure
  ConstrainedExtractResult.bind_pure_unit
  ConstrainedExtractResult.pick_bind
  ConstrainedExtractResult.pickSuchThat_bind_VeilM
  ConstrainedExtractResult.pickSubtype_bind_VeilM

open MultiExtractor in
attribute [multiExtractSimp]
  /- Run after the operand has been simplified, and only in extraction's simpset.
     `dsimproc_decl` itself does not register this with ordinary `dsimp`. -/
  simpExtractedValueLet

open MultiExtractor in
attribute [multiExtractSimp ↓] ConstrainedExtractResult.pure
  ConstrainedExtractResult.bind ConstrainedExtractResult.assume
  ConstrainedExtractResult.filterAuxM
  ConstrainedExtractResult.pick
  -- findOfCandidates Candidates.find ExtCandidates.rep ExtCandidates.core
  -- instEnumerationEqWithoutSubst
  ConstrainedExtractResult.pickList ConstrainedExtractResult.liftM ConstrainedExtractResult.ite
  ConstrainedExtractResult.val
  ConstrainedExtractResult.pickSuchThat_VeilM
  ConstrainedExtractResult.assume_VeilM
  ConstrainedExtractResult.require_VeilM
  ConstrainedExtractResult.pickList_bind ConstrainedExtractResult.pick_bind
  ConstrainedExtractResult.pickSuchThat_bind_VeilM
  ConstrainedExtractResult.bind_pure ConstrainedExtractResult.bind_pure_unit
  ConstrainedExtractResult.dite
  ConstrainedExtractResult.pickSubtype ConstrainedExtractResult.assumeSubtype
  ConstrainedExtractResult.pickSubtype_VeilM
  ConstrainedExtractResult.assumeSubtype_VeilM
  ConstrainedExtractResult.requireSubtype_VeilM
  ConstrainedExtractResult.pickSubtype_bind ConstrainedExtractResult.pickSubtype_bind_VeilM
  /- `change` wraps the new extraction goal in `id` as a type checkpoint. Expose
     its let-bound result so the projection simproc can remove the certificate. -/
  id

/-- Extract the execution result from a DivM-wrapped result. Unlike `getPostState`
which only returns `Option σ`, this preserves the return value of a successful
execution as well as information about assertion failures, both of which can be
used as counter-examples by the model checker. -/
@[inline]
def getExecutionResult (c : DivM ((Except ε α) × σ)) : Veil.ExecutionResult ε σ α :=
  match c with
  | .res ((.ok a, st)) => .success a st
  | .res ((.error e, st)) => .assertionFailure e st
  | .div => .divergence

/-- Extract the resulting post-state from a DivM-wrapped result pair. The
semantics of exceptions in Veil is that the whole computation is reverted, so
there is no post-state in the `error` case. -/
@[inline]
def getPostState (c : DivM ((Except ε α) × σ)) : Option σ :=
  getExecutionResult c |>.toPostState

def getAllPostStates (c : List (DivM ((Except ε α) × σ))) : List (Option σ) :=
  c.map getPostState

/-- Extract all valid states from a VeilMultiExecM computation -/
def extractValidStates (exec : Veil.VeilMultiExecM κᵣ Int ρ σ Unit) (rd : ρ) (st : σ) : List (Option σ) :=
  exec rd st |>.map Prod.snd |> getAllPostStates

/-- The valid states of a VeilMultiExecM computation, in the order of `extractValidStates`, each with
the log of the execution that reached it. -/
def extractValidStatesWithLog (exec : Veil.VeilMultiExecM κᵣ Int ρ σ Unit) (rd : ρ) (st : σ) :
    List (σ × List κᵣ) :=
  exec rd st |>.filterMap fun (log, r) => (getPostState r).map (·, log)

/-- The transitions of all labels, in label order, built in one pass and already split into the
successful ones and the assertion failures, which is how the model checker consumes them
(`EnumerableTransitionSystem.tr`). `next` is specialized in, so there is no closure per label, and
only the results that exist are allocated: no intermediate `(label, outcome)` list, no partition
afterwards. The model checker runs this on every state, and most labels fail their `require`, so
the per-label cost matters more than the per-result cost.

Each transition is labelled with `mk` of its label and the log of its result: the system labels it
with its label alone, and the pick source (`PickSource`) with the picks in the log as well.

The labels are traversed last to first and each label's results are pushed in front of `acc`,
which keeps the loop tail recursive and the order unchanged; the caller passes the reversed label
list, computed once rather than per state. -/
@[specialize]
def transitionsOfLabelsRev (next : κ → Veil.VeilMultiExecM κᵣ Int ρ σ Unit) (mk : κ → List κᵣ → κ')
    (rd : ρ) (st : σ) : List κ → Veil.Transitions κ' Int σ → Veil.Transitions κ' Int σ
  | [], acc => acc
  | l :: ls, acc =>
    match next l rd st with
    -- the usual case: `require` failed
    | [] => transitionsOfLabelsRev next mk rd st ls acc
    -- a deterministic step
    | [(log, r)] => transitionsOfLabelsRev next mk rd st ls (prependResult (mk l log) r acc)
    | rs => transitionsOfLabelsRev next mk rd st ls (prependResults l rs acc)
where
  /-- One result in front of the transitions. -/
  @[inline] prependResult (l : κ') (r : DivM ((Except Int Unit) × σ)) (acc : Veil.Transitions κ' Int σ) :
      Veil.Transitions κ' Int σ :=
    match r with
    | .res (.ok _, s) => { acc with successes := (l, s) :: acc.successes }
    | .res (.error e, s) => { acc with failures := ⟨l, e, s⟩ :: acc.failures }
    | .div => acc
  /-- Several results (a pick) in front of the transitions, in their order, with one allocation per
  result; `map` and `++` would cost four (`map` compiles to `mapTR`, `++` to `appendTR`). Only
  labels with two or more results get here. -/
  @[specialize] prependResults (l : κ) : List (List κᵣ × DivM ((Except Int Unit) × σ)) →
      Veil.Transitions κ' Int σ → Veil.Transitions κ' Int σ
    | [], acc => acc
    | (log, r) :: rs, acc => prependResult (mk l log) r (prependResults l rs acc)

/-- Extract all execution results, preserving successful return values. -/
def extractAllResults (exec : Veil.VeilMultiExecM κᵣ ε ρ σ α) (rd : ρ) (st : σ) : List (ExecutionResult ε σ α) :=
  exec rd st |>.map fun (_, st) => getExecutionResult st

end RuntimeExtraction

/-- The executable model of the module, as two definitions that take the same arguments:
`enumerableTransitionSystem`, which labels each transition with its label alone, and `pickSource`,
the same initial states and transitions with the picks that led to them, from which recovery takes
the picks of a counterexample trace. -/
meta def Module.assembleEnumerableTransitionSystem [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] [MonadTrace m] [MonadEnv m] [MonadOptions m] [AddMessageContext m] (mod : Module) : m (Array Command) := do
  mod.throwIfAlreadyDeclared enumerableTransitionSystemName
  mod.throwIfAlreadyDeclared pickSourceName

  -- Step 1: Use mkDerivedDefinitionsParamsMapFn pattern (like specializeActionsCore)
  let actionNames := Std.HashSet.ofArray $ mod.actions.map (·.name)
  let (baseParams, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (pure ·) (.derivedDefinition .actionLike actionNames)

  -- HACK: filter out `ρ`, `σ`, `IsSubStateOf` and `IsSubReaderOf` from `baseParams`
  -- ... and put them at the beginning of `extraParams` instead
  let (baseParams, others) := baseParams.partition fun p => !(p.kind matches .environmentState | .backgroundTheory | .moduleTypeclass .environmentState | .moduleTypeclass .backgroundTheory)
  let theoryStx ← mod.theoryStx
  let stateStx ← mod.stateStx
  let specializeToOther (p : Parameter) : Option Term :=
    match p.kind with
    | .environmentState => some stateStx
    | .backgroundTheory => some theoryStx
    | .moduleTypeclass .environmentState => some <| mkCIdent ``instIsSubStateOfRefl
    | .moduleTypeclass .backgroundTheory => some <| mkCIdent ``instIsSubReaderOfRefl
    | _ => none

  -- Step 2: Prepare injectedBinders
  let nextAct'Binders ← bindersToInjectForExecution mod
  let labelsId := mkVeilImplementationDetailIdent `labels
  let labelsBinder ← `(bracketedBinder| [$labelsId : $(mkIdent ``Veil.Enumeration) $(← mod.labelTypeStx)])
  let theoryId := mkVeilImplementationDetailIdent `theory
  let theoryBinder ← `(bracketedBinder| ($theoryId : $theoryStx))
  let injectedBinders := nextAct'Binders ++ #[labelsBinder, theoryBinder]

  -- Step 3: Build the bodies as struct literals
  let (sysBody, pickSourceBody) ← do
    let fieldConcrete ← `($fieldConcreteDispatcher $(← mod.uninterpretedParamIdents)*)
    let stateStx ← `($stateIdent $fieldConcrete)
    let labelStx ← mod.labelTypeStx
    let (CInit, CNext) := (mkVeilImplementationDetailIdent `CInit, mkVeilImplementationDetailIdent `CNext)
    let (th, st) := (mkVeilImplementationDetailIdent `th, mkVeilImplementationDetailIdent `st)
    let lbls := mkVeilImplementationDetailIdent `lbls
    let filterMap ← `($(mkIdent ``List.filterMap) $(mkIdent ``id))

    -- NOTE: Use the `ext` version of `initializer` below!!!
    let initExec ← `($(mkIdent <| toExtractedName <| toExtName initializerName) $theoryStx $stateStx $(← mod.uninterpretedParamIdents)*)
    let nextExec ← `($(mkIdent <| toExtractedName assembledNextActName) $theoryStx $stateStx $(← mod.uninterpretedParamIdents)*)
    let labelsRev ← `($(mkIdent ``List.reverse) (@$(mkIdent ``Veil.Enumeration.allValues) _ $labelsId))
    let sysBody ← `({
      $(mkIdent `initStates):ident :=
        let $CInit := $initExec
        $(mkIdent ``extractValidStates) $CInit $theoryId $(mkIdent ``default) |> $filterMap
      $(mkIdent `tr):ident := let $lbls := $labelsRev ; fun $th $st =>
        let $CNext := $nextExec
        $(mkIdent ``transitionsOfLabelsRev) $CNext (fun l _ => l) $th $st $lbls ⟨[], []⟩
      : $(mkIdent ``Veil.EnumerableTransitionSystem)
        $theoryStx ($(mkIdent ``List) $theoryStx)
        $stateStx ($(mkIdent ``List) $stateStx)
        $(mkIdent ``Int)
        $labelStx ($(mkIdent ``Veil.Transitions) $labelStx $(mkIdent ``Int) $stateStx)
        $theoryId
     })
    -- The same initial states and transitions, for the same theory, with the picks that led to them
    let pickSourceBody ← `({
      $(mkIdent `initStates):ident :=
        let $CInit := $initExec
        $(mkIdent ``extractValidStatesWithLog) $CInit $theoryId $(mkIdent ``default)
      $(mkIdent `tr):ident := let $lbls := $labelsRev ; fun $st =>
        let $CNext := $nextExec
        $(mkIdent ``transitionsOfLabelsRev) $CNext $(mkIdent ``Veil.ModelChecker.LabelWithPicks.mk) $theoryId $st $lbls ⟨[], []⟩
      : $(mkIdent ``Veil.ModelChecker.PickSource) $stateStx $labelStx
     })
    pure (sysBody, pickSourceBody)

  -- Step 4: Specialize `χ`, `χ_rep`, `χ_rep_lawful` and build the definitions
  let mkDef (name : Ident) (body : Term) : m Command := do
    let term ← buildingTermWithDefaultχSpecialized baseParams (others ++ extraParams)
      injectedBinders body mod .transitionSystem specializeToOther
    `(command| @[inline] def $name:ident := $(term.body))
  return #[← mkDef enumerableTransitionSystem sysBody, ← mkDef pickSource pickSourceBody]

end Veil.Extract
