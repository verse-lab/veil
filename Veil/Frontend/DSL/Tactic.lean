module

public meta import Veil.Frontend.DSL.Tactic.Core
public meta import Smt
-- smgmt's tactic only under the keyword `smgmt` (`Smgmt.Core`), so that lean-smt's `smt` stays
-- unambiguous
public meta import Smgmt.Core

public meta section

open Lean Elab Tactic Meta Simp Tactic.TryThis Parser.Tactic
namespace Veil

private def mkVeilSmtTactic : TacticM (TSyntax `tactic) := do
  let idents ← getPropsInContext
  let opts ← getOptions
  let fmfEnabled := veil.smt.finiteModelFind.get opts
  let timeout := veil.smt.timeout.get opts
  let trustEnabled := veil.smt.trust.get opts
  let fmfValue := if fmfEnabled then "true" else "false"
  let trustSmt := mkIdent <| if trustEnabled then ``true else ``false
  let embedBool := mkIdent <| if trustEnabled then ``false else ``true
  let solverOptions ← `(term| [("finite-model-find", $(Syntax.mkStrLit fmfValue)), ("nl-ext-tplanes", "true"), ("enum-inst-interleave", "true")])
  let smtTac ← `(tactic|
    open $(mkIdent `Classical):ident in
    smt
      ($(mkIdent `trust):ident := $trustSmt:ident)
      ($(mkIdent `embedBool):ident := $embedBool:ident)
      ($(mkIdent `model):ident := $(mkIdent ``true))
      ($(mkIdent `timeout):ident := $(mkIdent ``Option.some) $(quote timeout))
      ($(mkIdent `extraSolverOptions):ident := $solverOptions)
      [$[$idents:ident],*])
  if trustEnabled then
    return smtTac
  else
    return ← `(tactic| (veil_infer_nonempty; $smtTac:tactic))

/-- The cvc5 options of `veil.smt.backend "smgmt"`: those that `mkVeilSmtTactic` gives lean-smt,
and lean-smt's own defaults `cegqi-midpoint` and `simplification none` (`Smt/Reconstruct.lean`,
`defaultSolverOptions`). smgmt passes them to cvc5 only, not to z3 (with which it races cvc5). -/
private def smgmtSolverArgs (opts : Options) : String :=
  let fmf := if veil.smt.finiteModelFind.get opts then "--finite-model-find " else ""
  fmf ++ "--nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none"

/-- smgmt's options for `veil_smt`, unless they are set explicitly: `veil.smt.timeout` as the
solver's time limit `smt.timeout` and as the limit of each reconstruction step
`smt.reconstructTimeout` (smgmt's default, 10 s, made replays fail under load; the whole call stays
bounded by `smt.budget`, 2 × `smt.timeout`), and Veil's cvc5 options as `smt.solverArgs`. -/
private def smgmtOptions (opts : Options) : Options := Id.run do
  let mut opts := opts
  unless opts.contains `smt.timeout do
    opts := opts.set `smt.timeout (veil.smt.timeout.get opts)
  unless opts.contains `smt.reconstructTimeout do
    opts := opts.set `smt.reconstructTimeout (1000 * veil.smt.timeout.get opts)
  unless opts.contains `smt.solverArgs do
    opts := opts.set `smt.solverArgs (smgmtSolverArgs opts)
  return opts

/-- `veil_smt` with `veil.smt.backend "smgmt"`: smgmt uses all hypotheses itself and always
reconstructs the proof, so it gets the local `Nonempty` instances as lean-smt does when it
reconstructs. -/
private def mkVeilSmgmtTactic : TacticM (TSyntax `tactic) :=
  `(tactic| (veil_infer_nonempty; open $(mkIdent `Classical):ident in smgmt))

/-- Whether smgmt's error `ex` says that the solver proved the goal (and the replay failed):
lean-smt then finds no counterexample either. -/
private def smgmtSolverProved (ex : Exception) : TacticM Bool := do
  let msg ← ex.toMessageData.toString
  return (msg.splitOn "the solver proved the goal").length > 1 || (msg.splitOn "said `unsat`").length > 1

/-- After smgmt failed on a VC: ask lean-smt (trusted, quick) for a counterexample, so that Veil
reports the VC as disproven with a model, as with `veil.smt.backend "lean-smt"`. Only the model
is kept: the state is restored afterwards, so lean-smt never closes the goal, and only its `sat`
answers are passed on to the VC's result channel (`Smt.asyncState`). -/
private def leanSmtCounterexample : TacticM Unit := do
  let state := Smt.asyncState.getState (← getEnv)
  let some resultCh := state.ch | return
  let tmp ← Std.CloseableChannel.new
  let saved ← saveState
  try
    modifyEnv (Smt.asyncState.modifyState · fun s => { s with ch := some tmp })
    withOptions (·.set `veil.smt.trust true |>.set `veil.smt.backend "lean-smt") do
      withoutRecover <| evalTactic (← mkVeilSmtTactic)
  catch _ => pure ()
  saved.restore
  try let _ ← tmp.close catch _ => pure ()
  while true do
    let some (id, out) := (← tmp.recv).get | break
    if out matches .result (.sat _) then
      try Std.CloseableChannel.Sync.send resultCh (id, out) catch _ => pure ()

def elabVeilSmt (stx : Syntax) (trace : Bool := false) : DesugarTacticM Unit := withBackwardsCompatibility <| veilWithMainContext do
  if veilSmtUsesSmgmt (← getOptions) then
    let tac ← mkVeilSmgmtTactic
    if trace then
      addSuggestion stx tac
      return
    try
      withOptions smgmtOptions <| veilEvalTactic tac
    catch ex =>
      if veil.smt.smgmtCounterexamples.get (← getOptions) && !(← smgmtSolverProved ex) then
        leanSmtCounterexample
      throw ex
    return
  -- It's necessary to `open Classical` to make proof reconstruction work.
  -- Otherwise, sometimes it fails due to failing to infer `Decidable` instances.
  let auto_tac ← mkVeilSmtTactic
  if trace then
    addSuggestion stx auto_tac
  else
    veilEvalTactic auto_tac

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
