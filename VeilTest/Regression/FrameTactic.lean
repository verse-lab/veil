module
public import Veil

veil module FrameTactic

type node
immutable individual enabled : Bool
individual counter : Nat
relation live : node → Bool
individual history : List Nat

after_init { counter := 0; live N := false; history := [] }
action write (n : node) {
  require counter = 0
  let m ← pick node
  require m = n
  live m := true
}
action reset { counter := 1 }
set_option veil.experimental.wpCompact false
action chooseUpdate (n : node) {
  if enabled then
    require counter = 0
    live n := true
  else
    counter := 1
}
transition keep { counter' = counter }
invariant [bound] enabled = true → counter ≤ 2
invariant [nested.zero] counter = 0
invariant [emptyLog] history = []
invariant [hasHistory] ∃ (k : Nat), k ∈ history
invariant [noLive] ¬ live N

#gen_spec

-- Run the tactic on the same unsimplified public statements as a discharger.
-- Every positive example is separately accepted as a theorem by Lean.
open Lean Elab Command Veil in
run_cmd do
  let mod ← getCurrentModule
  let mgr ← Verifier.readVCManager
  for (name, framed) in [(`chooseUpdate_hasHistory, true), (`chooseUpdate_noLive, false),
      (`chooseUpdate_bound, false)] do
    let some vc := mgr.nodes.valuesArray.find? (·.name == name) | throwError "missing {name}"
    unless vc.dischargers[0]?.any (·.id.name.toString.endsWith "_FRAME") == framed do
      throwError "unexpected frame registration for {name}"
  for (act, inv) in [(`write, `bound), (`write, `nested.zero), (`write, `emptyLog),
      (`reset, `noLive), (`chooseUpdate, `hasHistory)] do
    let vc ← mod.mkInvariantGoalVC (mkIdent act) (mkIdent inv) .wp
    elabCommand (← `(example $(vc.params)* : $(vc.statement) := by veil_frame))
  for (act, inv, style) in [(`write, `noLive, VCStyle.wp), (`reset, `nested.zero, .wp),
      (`chooseUpdate, `noLive, .wp), (`chooseUpdate, `nested.zero, .wp),
      (`initializer, `emptyLog, .wp), (`write, `doesNotThrow, .wp), (`keep, `emptyLog, .tr)] do
    let vc ← mod.mkInvariantGoalVC (mkIdent act) (mkIdent inv) style
    let succeeded ← liftTermElabM do
      let target ← vc.toVCStatement.type
      try
        discard <| mkFrameProof mod target
        return true
      catch _ => return false
    if succeeded then throwError "unexpected frame proof for {act}/{inv}"

end FrameTactic
