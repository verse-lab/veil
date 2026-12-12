module
public import Veil

/-! The frame rule on an action with an `if`: a field the action leaves alone on both branches is
unchanged, so a clause reading only such fields is framed (and proved by the frame); a field it
updates on one branch is changed. -/

veil module FrameIf

type node
individual counter : Nat
relation live : node → Bool
individual other : Nat
function score : node → Nat

after_init { counter := 0; live N := false; other := 0; score N := 0 }
action branchy (n : node) {
  require counter ≤ 5
  if counter = 0 then
    counter := 1
  else
    live n := true
}
action nested (n : node) {
  if counter = 0 then
    if live n then
      counter := 2
    else
      counter := 3
}
-- `let`s before a guard: `letEq` bindings above the guard's binder.
action letted (n : node) {
  let c := counter
  require c ≤ 7
  let b := live n
  if b then
    counter := c + 1
}
action plain { counter := counter + 1 }
invariant [otherZero] other = 0
invariant [counterSmall] counter ≤ 10
invariant [noLive] ¬ live N
-- A function-valued field the actions leave alone (eta-expanded in the extracted WP).
invariant [scoreZero] score N = 0

#gen_spec

open Lean Veil in
run_cmd do
  let mgr ← Verifier.readVCManager
  for (name, framed) in [(`branchy_otherZero, true), (`nested_otherZero, true),
      (`plain_otherZero, true), (`plain_noLive, true),
      (`letted_otherZero, true), (`letted_counterSmall, false),
      (`branchy_scoreZero, true), (`letted_scoreZero, true),
      -- Like `nested`: `live`, read under the `if` and written on no branch, is unchanged.
      (`letted_noLive, true),
      -- `branchy` changes `counter` on one branch and `live` on the other.
      (`branchy_counterSmall, false), (`branchy_noLive, false), (`nested_counterSmall, false),
      -- `nested` reads `live` in an inner condition and writes it on no branch: unchanged.
      (`nested_noLive, true),
      (`plain_counterSmall, false)] do
    let some vc := mgr.nodes.valuesArray.find? (·.name == name) | throwError "missing {name}"
    let names := vc.dischargers.map fun d => (d.id.name.toString.splitOn "_").getLast!
    unless names.contains "FRAME" == framed do throwError "unexpected dischargers {names} for {name}"

open Lean Elab Command Veil in
run_cmd do
  let results ← Verifier.waitFilteredSync VCMetadata.isInduction
  for name in [`branchy_otherZero, `nested_otherZero, `nested_noLive, `letted_otherZero, `letted_noLive,
      `branchy_scoreZero] do
    let some vc := results.vcs.find? (·.name == name) | throwError "missing {name}"
    unless vc.status.any (·.kindString == "proven") && vc.timing.dischargers[0]!.result.any (·.isSuccessful)
        && !vc.proofHasSorry do
      throwError "{name} not proved by its frame attempt"

end FrameIf
