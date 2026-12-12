module

public meta import Veil.Frontend.DSL.Module.Elaborators.Verification
public meta import Lentil

public meta section

open Lean Elab Command

namespace Veil

/-- Declare a proof-side sequent over the current model after `#gen_spec`. The module parameters
and theory `th` are bound for the statement and proof. Write the temporal hypotheses on the left
of `|-tl-` and name them with `tstart` in the proof.
For the premise-free form `|-tl- Q`, `rw [Lentil.valid_eq_true_implies]` prepares `tstart`.
A premise that several lemmas share, such as a long fairness condition, can be named once with
`veil_temporal_def`.

`veil_temporal_lemma step (n : node) : P |-tl- Q := by ...` proves the theorem `step` inline.
Omit `:= ...` to declare only the proposition `step.ProofObligation`. A later
`prove_veil_temporal_lemma step := by ...` in the scope of the same model supplies the proof. -/
syntax (name := temporalLemma) "veil_temporal_lemma " ident bracketedBinder* " : " term
  (" := " term)? : command

/-- Prove a temporal lemma that `veil_temporal_lemma` declared without a proof. Model and user
parameters are introduced under the same names as in its declaration.

Like `veil_temporal_lemma`, this command must be in the scope of the model that declared the
lemma: inside its `veil module`, after `#gen_spec`. The proof reads its atoms and runs
`unveil_temporal` against that model. Veil does not carry this scope into an importing file.
A tool that restores the scope there, such as InVeil's `#harness_try_scope`, can run the
command in that file. -/
syntax (name := proveTemporalLemma) "prove_veil_temporal_lemma " ident " := " term : command

-- Use Lean's incremental multi-command macro expansion. A changed statement invalidates the
-- following proof, while an edit within the proof can reuse its unchanged tactic prefix.
macro_rules
  | `(command| veil_temporal_lemma $name:ident $bs:bracketedBinder* : $ty := $proof) => withRef name do
    let header ← `(command| veil_temporal_lemma $name:ident $bs:bracketedBinder* : $ty)
    let body ← `(command| prove_veil_temporal_lemma $name:ident := $proof)
    return mkNullNode #[header, body]

-- Fix the state type even for a sequent with only pure atoms.
private partial def temporalLemmaStatement (ty : Term) : CommandElabM Term := do
  match ty with
  | `(($ty)) => temporalLemmaStatement ty
  | `($p:tlfml |-tl- $q:tlfml) =>
    `(Lentil.pred_implies (α := $environmentState) [tlfml| $p] [tlfml| $q])
  | `(|-tl- $q:tlfml) => `(Lentil.valid (α := $environmentState) [tlfml| $q])
  | _ => throwErrorAt ty "expected a temporal sequent `P |-tl- Q` or `|-tl- Q`"

@[command_elab temporalLemma]
def elabVeilTemporalLemma : CommandElab := fun stx => do
  let `(command| veil_temporal_lemma $name:ident $bs:bracketedBinder* : $ty) := stx
    | throwUnsupportedSyntax
  let mod ← getCurrentModule (errMsg := "veil_temporal_lemma must be in the scope of a Veil module")
  let mod ← mod.ensureVerificationSpec name
  let (base, extra) ← mod.temporalProofParams
  let params ← (base ++ extra).mapM fun p => p.binder >>= mkImplicitBinder
  let th := mkIdent `th
  let target := mkIdentFrom name (name.getId ++ `ProofObligation)
  -- Refuse a name that is taken, such as an action's, before declaring its obligation.
  discard <| withRef name <| Elab.mkDeclName (← getCurrNamespace) { visibility := .public } name.getId
  let statement ← temporalLemmaStatement ty
  withScope (fun s => { s with opts := veil.temporal.moduleAtoms.set s.opts true }) do
    elabCommand (← `(command| public abbrev $target : Prop :=
      ∀ $[$params]* ($th : $environmentTheory) $[$bs]*, veil_tlfml_theory_fields% ($statement)))

/-- Define a temporal formula of the module (`Veil.temporalDefinition`): a `Lentil.pred` over the module
parameters and the theory `th`, with the same parameters as the obligation of a temporal lemma. Register it in
the module, so that its name stands for it in the formulas of the module (`Veil.elabTlfmlTerm`). -/
@[command_elab temporalDefinition]
def elabVeilTemporalDefinition : CommandElab := fun stx => do
  let `(command| veil_temporal_def $name:ident $[$bs?]? := $formula) := stx | throwUnsupportedSyntax
  let mod ← getCurrentModule (errMsg := "veil_temporal_def must be in the scope of a Veil module")
  let mod ← mod.ensureVerificationSpec name
  withRef name <| mod.throwIfAlreadyDeclared name.getId
  let (base, extra) ← mod.temporalProofParams
  let params ← (base ++ extra).mapM fun p => p.binder >>= mkImplicitBinder
  let userParams ← explicitBindersToParameters bs? name.getId
  let userBinders ← userParams.mapM (·.binder)
  let th := mkIdent `th
  withScope (fun s => { s with opts := veil.temporal.moduleAtoms.set s.opts true }) do
    elabCommand (← `(command| public noncomputable def $name:ident $[$params]* ($th : $environmentTheory)
        $[$userBinders]* : Lentil.pred $environmentState :=
      veil_tlfml_theory_fields% [tlfml| $formula]))
  -- A definition that failed to elaborate has reported its error already.
  unless (← getEnv).contains ((← getCurrNamespace) ++ name.getId) do return
  let dd : DerivedDefinition :=
    { name := name.getId, kind := .temporal, params := userParams, extraParams := extra,
      derivedFrom := {}, stx := some ⟨stx⟩ }
  let mod ← mod.registerDerivedDefinition dd
  localEnv.modifyModule (fun _ => mod)

/-- The argument of `Enabled`, `𝒲ℱ` or `𝒮ℱ` is an action, so it cannot be a temporal definition. This is
reported before Lentil reads the definition as an ordinary Lean term. Lentil reads any other argument. -/
@[term_elab Lentil.actionFromTlfml] def elabTemporalDefinitionAsAction : Term.TermElab := fun stx _ => do
  let `(action_from_tlfml% $f) := stx | throwUnsupportedSyntax
  let some t ← Lentil.tlfmlTermAtom? f | throwUnsupportedSyntax
  let some (a, _) := actionApp? t | throwUnsupportedSyntax
  let some (_, dd) ← temporalDefinitionAtom? a | throwUnsupportedSyntax
  throwTemporalDefinitionAsAction a dd

/-- Likewise for an atom of an action formula, as `fair n` in `𝒲ℱ (send n ∨ fair n)`. -/
@[term_elab Lentil.actionFormulaFromTerm] def elabTemporalDefinitionInActionFormula : Term.TermElab :=
  fun stx _ => do
    let `(action_formula_from_term% $t) := stx | throwUnsupportedSyntax
    let some (a, _) := actionApp? t | throwUnsupportedSyntax
    let some (_, dd) ← temporalDefinitionAtom? a | throwUnsupportedSyntax
    throwTemporalDefinitionAsAction a dd

-- The generated `σ_sub` binder identifies the model even when the sequent uses another model's state.
private def obligationState? : Expr → Option Name
  | .forallE name binderType body _ =>
    if name == environmentSubStateName then
      match_expr binderType with
      | IsSubStateOf state _ => state.getAppFn'.constName?
      | _ => none
    else obligationState? body
  | _ => none

@[command_elab proveTemporalLemma, incremental]
def elabProveVeilTemporalLemma : CommandElab := fun stx => do
  let `(command| prove_veil_temporal_lemma $name:ident := $proof:term) := stx | throwUnsupportedSyntax
  let mod ← getCurrentModule (errMsg := m!"prove_veil_temporal_lemma must be in the scope of the \
    Veil module that declared `{name.getId}`")
  mod.throwIfSpecNotFinalized
  let target := mkIdentFrom name (name.getId ++ `ProofObligation)
  let obligation? ← try some <$> liftCoreM (realizeGlobalConstNoOverloadWithInfo target)
    catch err => if ← MonadLog.hasErrors then pure none else throw err
  -- In `veil_temporal_lemma … := …`, a statement that failed has reported its error already.
  let some obligation := obligation? | return
  let info ← getConstInfoDefn obligation
  unless obligationState? info.value == some (← resolveGlobalConstNoOverloadCore stateName) do
    throwErrorAt name "`{obligation.getPrefix}` is not a temporal lemma of the Veil module \
      `{mod.name}`: prove it in the scope of the module that declared it"
  let thm := mkIdentFrom name (`_root_ ++ obligation.getPrefix)
  let names := info.value.getForallBinderNames.toArray.map mkIdent
  let steps ← match proof with
    | `(by $tacs:tacticSeq) => pure (tacticSeqSteps tacs)
    | _ => pure (tacticSeqSteps (← `(tacticSeq| exact $proof)))
  -- Unfold exactly the outer proposition so that Lentil (and ordinary Lean callers) see the
  -- original theorem signature, including implicit and instance arguments.
  withInitQuotContext (some (hash obligation)) <| withRef name <|
    withScope (fun s => { s with opts := veil.temporal.moduleAtoms.set s.opts true }) do
      elabCommand (← `(command| public theorem $thm : veil_delta% $(mkCIdentFrom name obligation) := by
        intro $names:ident*
        $steps;*))

end Veil
