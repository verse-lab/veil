module

public meta import Veil.Frontend.DSL.Tactic.Core
public meta import Smt

public meta section

open Lean Elab Tactic Meta Simp Tactic.TryThis Parser.Tactic
namespace Veil

/-- Whether lean-smt translates the query for the goal of `mv` (`False` when
`withGoal` is false) with hints `hs`: the preprocessing and translation `smt`
does (with `embedBool`), without the solver. Nothing it does is kept. -/
def smtTranslates (mv : MVarId) (hs : Array Expr) (embedBool : Bool)
    (withGoal := true) (mono := false) : MetaM Bool :=
  withoutModifyingState <| mv.withContext do
    try
      let goal ← if withGoal then mv.getType else pure (mkConst ``False)
      let mv₀ := (← mkFreshExprMVar goal).mvarId!
      let keep ← hs.foldlM (fun s h => return (← (Expr.collectFVars h).run s).snd) {}
      let mv₀ ← mv₀.cleanup keep.fvarIds
      mv₀.withContext do
        let input := if mono then #[Smt.Preprocess.mono] else
          #[Smt.Preprocess.pushHintsToCtx, Smt.Preprocess.intros, Smt.Preprocess.negateGoal]
        let steps := input ++ #[Smt.Preprocess.normalize, Smt.Preprocess.embeddingWithConfig { embedBool }]
        let ⟨_, hs₁, mv₁⟩ ← Smt.Preprocess.applySteps mv₀ hs steps
        mv₁.withContext do
          let (fvNames, _) ← Smt.genUniqueFVarNames
          let cmds ← Smt.prepareSmtQuery hs₁.toList fvNames
          let query := Smt.Translate.Command.cmdsAsQuery (.setLogic "ALL" :: cmds)
          let parsed ← cvc5.run do
            let solver ← cvc5.Solver.new (← cvc5.TermManager.new)
            discard <| Smt.runQuery solver query
          return parsed.isOk
    catch _ => return false

initialize registerTraceClass `veil.smt.droppedHints

/-- The hints of `idents` lean-smt can translate, and the names of those left
out. A hypothesis it cannot translate (e.g. the `List`-typed laws of a `TSet`
instance that `veil_fol` splits into the context: `incorrect number of universe
levels List`) would fail the whole call, though the goal may not need it. When
the goal itself does not translate, or all hints translate together with it,
`idents` is kept; otherwise each hint is tried on its own (against `False`, so
that the goal is not preprocessed again for each). -/
private def translatableHints (idents : Array Ident) (embedBool mono : Bool) :
    TacticM (Array Ident × Array Name × Bool) := do
  let mv ← getMainGoal
  let lctx ← getLCtx
  let hints := idents.map fun id => (id, (lctx.findFromUserName? id.getId).map (mkFVar ·.fvarId))
  let hs := hints.filterMap (·.2)
  if !(← smtTranslates mv #[] embedBool (mono := mono)) then
    return (idents, #[], false)
  if ← smtTranslates mv hs embedBool (mono := mono) then
    return (idents, #[], true)
  let kept ← hints.filterMapM fun (id, h?) => do
    match h? with
    | none => return some id
    | some h => return if ← smtTranslates mv #[h] embedBool (withGoal := false) (mono := mono) then some id else none
  return (kept, idents.filterMap fun id => if kept.contains id then none else some id.getId, false)

/-- Run `tac`, an `smt` call from which the hints `dropped` were left out, so that a
`sat` answer reaches the caller's event stream (`Smt.asyncState`) as `unknown`
(`HINTS_DROPPED`): a model of fewer premises is no counterexample. An `unsat` stays a
proof, since leaving hypotheses out only weakens the query. Its other events pass
unchanged, under the call's own id. -/
private def withInconclusiveModel (reason : String) (tac : DesugarTacticM Unit) : DesugarTacticM Unit := do
  let some ch := (Smt.asyncState.getState (← getEnv)).ch | tac
  let own ← Std.CloseableChannel.new
  modifyEnv (Smt.asyncState.modifyState · fun s => { s with ch := some own })
  let forward : DesugarTacticM Unit := do
    modifyEnv (Smt.asyncState.modifyState · fun s => { s with ch := some ch })
    try own.close catch _ => pure ()
    while true do
      let some (id, out) := (← own.recv).get | break
      let out := match out with
        | .result (.sat _) => .result (.unknown reason)
        | out => out
      Std.CloseableChannel.Sync.send ch (id, out)
  try tac catch ex => forward; throw ex
  forward

register_option veil.smt.monoFallback : Bool := {
  defValue := false
  descr := "try mono after a failed SMT attempt whose query or hypotheses do not translate"
}

initialize registerTraceClass `veil.smt.monoFallback

/-- Forward only the default attempt's events if it succeeds. A failed
translation-triggered attempt is observationally replaced by the mono
attempt, so a discarded error/unknown cannot mask its proof in the VC manager. -/
private def tryBeforeMono (tac : DesugarTacticM Unit) : DesugarTacticM Bool := do
  let saved ← Tactic.saveState
  let stream := Smt.asyncState.getState (← getEnv)
  let pending ← stream.ch.mapM fun _ => Std.CloseableChannel.new
  if pending.isSome then
    modifyEnv (Smt.asyncState.modifyState · fun s => { s with ch := pending })
  let ok ← try
      tac
      pure (← Tactic.getUnsolvedGoals).isEmpty
    catch ex =>
      trace[veil.smt.monoFallback] ex.toMessageData
      pure false
  let used := (Smt.asyncState.getState (← getEnv)).index
  unless ok do saved.restore
  if let (some pending, some ch) := (pending, stream.ch) then
    modifyEnv (Smt.asyncState.modifyState · fun s => { s with ch := stream.ch, index := used })
    pending.close
    if ok then
      while true do
        let some event := (← pending.recv).get | break
        Std.CloseableChannel.Sync.send ch event
  return ok

private def mkVeilSmtTactic (mono := false) : TacticM (TSyntax `tactic × Array Name × Bool) := do
  let opts ← getOptions
  let (idents, dropped, translated) ← translatableHints (← getPropsInContext) (!veil.smt.trust.get opts) mono
  let fmfEnabled := veil.smt.finiteModelFind.get opts
  let timeout := veil.smt.timeout.get opts
  let rlimit := veil.smt.rlimit.get opts
  let trustEnabled := veil.smt.trust.get opts
  let fmfValue := if fmfEnabled then "true" else "false"
  let trustSmt := mkIdent <| if trustEnabled then ``true else ``false
  let showModel := mkIdent <| if mono then ``false else ``true
  let monoOption := mkIdent <| if mono then ``true else ``false
  let embedBool := mkIdent <| if trustEnabled then ``false else ``true
  let mut options ← #[`(term| ("finite-model-find", $(Syntax.mkStrLit fmfValue))),
    `(term| ("nl-ext-tplanes", "true")), `(term| ("enum-inst-interleave", "true"))].mapM id
  if rlimit != 0 then
    options := options.push (← `(term| ("rlimit-per", $(Syntax.mkStrLit (toString rlimit)))))
  let solverOptions ← `(term| [$options,*])
  let smtTac ← `(tactic|
    open $(mkIdent `Classical):ident in
    smt
      ($(mkIdent `mono):ident := $monoOption:ident)
      ($(mkIdent `trust):ident := $trustSmt:ident)
      ($(mkIdent `embedBool):ident := $embedBool:ident)
      ($(mkIdent `model):ident := $showModel:ident)
      ($(mkIdent `timeout):ident := $(mkIdent ``Option.some) $(quote timeout))
      ($(mkIdent `extraSolverOptions):ident := $solverOptions)
      [$[$idents:ident],*])
  if trustEnabled then
    return (smtTac, dropped, translated)
  else
    return (← `(tactic| (veil_infer_nonempty; $smtTac:tactic)), dropped, translated)

def elabVeilSmt (stx : Syntax) (trace : Bool := false) : DesugarTacticM Unit := withBackwardsCompatibility <| veilWithMainContext do
  -- It's necessary to `open Classical` to make proof reconstruction work.
  -- Otherwise, sometimes it fails due to failing to infer `Decidable` instances.
  let (autoTac, dropped, translated) ← mkVeilSmtTactic
  if trace then
    addSuggestion stx autoTac
    return
  let runDefault : DesugarTacticM Unit := do
    if dropped.isEmpty then
      veilEvalTactic autoTac
    else
      trace[veil.smt.droppedHints] m!"dropped hypotheses: {dropped}"
      let reason := s!"HINTS_DROPPED: {dropped.size} ({", ".intercalate (dropped.toList.map toString)}): a model of the remaining premises, not a counterexample"
      withInconclusiveModel reason (veilEvalTactic autoTac)
  if translated || !veil.smt.monoFallback.get (← getOptions) then
    runDefault
  else if !(← tryBeforeMono runDefault) then
    let (monoTac, monoDropped, _) ← mkVeilSmtTactic (mono := true)
    trace[veil.smt.monoFallback] m!"retry with mono, dropped hypotheses: {monoDropped}"
    withInconclusiveModel s!"SAT_WITH_MONO: dropped {monoDropped}" (veilEvalTactic monoTac)

@[tactic veil_smt, tactic veil_smt_trace]
def elabVeilSmtTactics : Tactic := fun stx => do
  let res : DesugarTacticM Unit :=
  match stx with
  | `(tactic| veil_smt%$tk) => do
    withTraceNode `veil.perf.tactic (fun _ => return "veil_smt") $ elabVeilSmt tk
  | `(tactic| veil_smt?%$tk) => do
    withTraceNode `veil.perf.tactic (fun _ => return "veil_smt?") $ elabVeilSmt tk true
  | _ => throwUnsupportedSyntax
  res.runByOption stx

end Veil
