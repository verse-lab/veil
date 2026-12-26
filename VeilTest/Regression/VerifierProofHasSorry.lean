module
public import Veil

/-- warning: declaration uses `sorry` -/
#guard_msgs in
public theorem unfinished : False := by sorry
public theorem helper : False := unfinished

-- Only the initializer needs the custom solver. The frame proof for keep
-- must stay clean even though a different VC uses the unfinished helper.
macro_rules
  | `(tactic| veil_solve) => `(tactic| exact False.elim helper)

veil module ReportSorry
set_option veil.solver "custom"
individual value : Nat
after_init { value := 1 }
action keep { pure () }
invariant [zero] value = 0
#gen_spec

/--
info: Initialization must establish the invariant:
  doesNotThrow ... ✅
  zero ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  keep
    doesNotThrow ... ✅
    zero ... ✅
---
warning: Proof of `initializer_zero` depends on `sorry`.
-/
#guard_msgs in
#check_invariants

#gen_theorems

open Lean Elab Command Veil in
run_cmd do
  let mgr ← Verifier.readVCManager
  let cache ← IO.mkRef ({} : ProofDependencyCache)
  for (name, expected) in [(`initializer_zero, true), (`keep_zero, false)] do
    let some vc := mgr.nodes.valuesArray.find? (·.name == name)
      | throwError "missing VC {name}"
    let axioms ← collectAxioms (`ReportSorry ++ name)
    unless axioms.contains ``sorryAx == expected do
      throwError "unexpected axioms for {name}: {axioms}"
    let report ← liftCoreM <| mkVCResult mgr vc.uid false (some cache)
    unless report.status == some .proven && report.proofHasSorry == expected do
      throwError "{name}: proofHasSorry = {report.proofHasSorry}, axioms = {axioms}"
    -- A second poll should reuse the witness even with an empty declaration cache.
    cache.modify fun c => { c with declarations := {} }
    let again ← liftCoreM <| mkVCResult mgr vc.uid false (some cache)
    unless again.proofHasSorry == expected && (← cache.get).declarations.isEmpty do
      throwError "{name}: did not reuse the cached proofHasSorry result"

end ReportSorry
