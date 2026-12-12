module

public meta import Veil.Liveness.Tactics

public meta section

open Lean Elab Tactic

namespace Veil.Liveness

/-- Fix the module's implicit arguments available in this proof before handing the
application to `thave`. In particular, a sort can be absent from the sequent itself. -/
private def atCurrentTheory (decl : Ident) (signature : Expr) (leanArgs : Array Term := #[]) :
    TacticM Term := do
  let ctx ← getLCtx
  let goal ← Lentil.ProofMode.cleanupAnnotAndMore (← getMainTarget)
  let_expr Lentil.ProofMode.Entails state _ _ := goal | throwError "expected a temporal proof-mode goal"
  let mut namedArgs := #[]
  for name in signature.getForallBinderNames.takeWhile (· != `th) do
    let arg? := if name == environmentStateName then some state
      else (ctx.findFromUserName? name).map (·.toExpr)
    if let some e := arg? then
      let arg ← Term.exprToSyntax e
      namedArgs := namedArgs.push (← `(Lean.Parser.Term.namedArgument| ($(mkIdent name) := $arg)))
  `(term| ($decl $namedArgs:namedArgument* $(mkIdent `th) $leanArgs*))

/-- Check the conclusion of a generated property proof against the resolved property.
This also works in ordinary Lean proofs outside the source module's command scope. -/
private def propertyProof? (env : Environment) (prop suffix : Name) : Option ConstantVal := do
  let name := prop ++ suffix
  let proof ← match ← env.find? name with
    | .thmInfo info => some info.toConstantVal
    | .axiomInfo info => do
      -- Lean can import a public theorem with just its type.
      guard (env.getModuleIdxFor? name).isSome
      return info.toConstantVal
    | _ => none
  let ty := proof.type.getForallBody
  guard (ty.isAppOfArity ``Lentil.pred_implies 3 && ty.appArg!.getAppFn'.isConstOf prop)
  return proof

/-- `thave_veil_temporal_lemma h := progress n ⟨hNext, hFair⟩` applies a
`veil_temporal_lemma` at the current theory `th`. Its remaining arguments
have the same meaning as in Lentil's `thave`.

For a proved temporal property, `thave_veil_temporal_lemma h := live` uses
`hass`, `hInit`, `hNext` and `hInv` from the temporal proof and unfolds the
property in `h`. Additional arguments specialize that formula in proof mode. -/
elab "thave_veil_temporal_lemma " h:ident " := " app:term : tactic =>
  withMainContext do
    let (src, args) ← match app with
      | `($src:ident $args:term*) => pure (src, args)
      | `($src:ident) => pure (src, #[])
      | _ => throwErrorAt app "expected a temporal lemma or property name followed by its arguments"
    let decl ← realizeGlobalConstNoOverloadWithInfo src
    let env ← getEnv
    let declId := mkCIdentFrom src decl
    -- Over the abstract state, the `Decidable` parameters of a general declaration are
    -- classical, as in the statement of `prove_temporal_by (abstract)`.
    let abstract ← isAbstractSequent
    let evalHave (tac : TSyntax `tactic) : TacticM Unit := do
      evalTactic (← if abstract then `(tactic| open $(mkIdent `Classical):ident in $tac:tactic) else pure tac)
    -- `veil_temporal_lemma` states the theorem `decl` as the proposition `decl.ProofObligation`.
    let obligation := decl ++ `ProofObligation
    if let some (.defnInfo obligationInfo) := env.find? obligation then
      let expected ← Meta.mkConstWithFreshMVarLevels obligation
      let actual ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels decl)
      unless ← Meta.isDefEq actual expected do
        throwErrorAt src "`{decl}` does not prove `{obligation}`"
      let signature := obligationInfo.value
      -- The trailing arguments that name proof-mode hypotheses, as `h` or `⟨h₁, h₂⟩`, are the
      -- temporal premises. The arguments before them, at most one per parameter of the lemma,
      -- go with the theorem: `advance 0 h` overrides an optional `(n := 1)`, while `advance h`
      -- keeps it. `thave` specializes the result with any further argument.
      let some (_, hyps) ← Lentil.ProofMode.recognizeEntailsHypsFromGoal
        | throwError "expected a temporal proof-mode goal"
      let mut premises := 0
      for arg in args.reverse do
        let named ← try discard <| Lentil.ProofMode.resolveTemporalHypArg hyps arg; pure true
          catch _ => pure false
        unless named do break
        premises := premises + 1
      let userBinders := (signature.getForallBinderNames.dropWhile (· != `th)).drop 1
      let maxLeanArgs := min args.size userBinders.length
      let leanArgs := min (args.size - premises) maxLeanArgs
      let apply (count : Nat) : TacticM Unit := do
        let head ← atCurrentTheory declId signature (args.extract 0 count)
        evalHave (← `(tactic| thave $h := $head $(args.extract count args.size)*))
      -- A premise that also names a Lean local, as `h` in `countBound h` after `let h : Nat := 2`,
      -- can be meant for a parameter of the lemma. It is read so only when the premises fail.
      -- When no reading works, the error of the premises is reported.
      let lctx ← getLCtx
      let mut ambiguous := 0
      for arg in args.extract leanArgs maxLeanArgs do
        unless arg.raw.isIdent && (lctx.findFromUserName? arg.raw.getId).isSome do break
        ambiguous := ambiguous + 1
      if ambiguous == 0 then
        apply leanArgs
        return
      try withoutRecover (apply leanArgs)
      catch err =>
        for extra in List.range ambiguous do
          try
            withoutRecover (apply (leanArgs + extra + 1))
            return
          catch _ => pure ()
        throw err
      return
    let general := propertyProof? env decl `_proof
    let abstractProof := propertyProof? env decl `_abstract_proof
    let some proof := (if abstract then abstractProof <|> general else general <|> abstractProof)
      | throwErrorAt src "no Veil temporal proof of `{decl}` is available"
    let head ← atCurrentTheory (mkCIdentFrom src proof.name) proof.type
    evalHave (← `(tactic| thave $h := $head $(mkIdent `hass)
      ⟨$(mkIdent `hInit), $(mkIdent `hNext), $(mkIdent `hInv)⟩))
    evalTactic (← `(tactic| tdsimp only [$declId:ident] at $h:ident))
    unless args.isEmpty do
      evalTactic (← `(tactic| tspecialize $h:ident $args*))

end Veil.Liveness
