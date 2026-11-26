module

public import Veil

set_option veil.parametricActions true

/-!
# Regression: a parametric field write leaves the action's result closed

Extraction turns a field write of a parametric action into `modifyGet` of a pair, `PUnit.unit` and
the updated state. The compiler binds the components in order. When the unit came first and the new
field value branched inside an earlier branch, the unit became a join point parameter, so every
transition allocated its result `Except.ok ()` instead of using a closed constant. Both actions below
did; the concrete path never did. The check reads the IR of the checker (`veil.modelChecker.irOnly`):
the declarations compiled from these actions may not construct an `Except.ok` themselves.
-/

veil module ParametricWriteResult

type node
relation r1 : node → Bool
relation r2 : node → Bool
individual flag : Bool
individual b : Bool
function count : node → Nat

#gen_state

after_init { r1 N := false; r2 N := false; flag := false; b := false; count N := 0 }

-- Inserting into a set tests for membership first, so both new values branch.
action writeTwo (n : node) { r1 n := true; r2 n := true }

-- The shape of `NonCounterStep` in `Examples/Puzzles/Prisoners.lean`.
action stepOrFlip (i j : node) {
  require i ≠ j
  if (!flag) ∧ (count i < 2) then
    flag := true
    count i := count i + 1
  else
    b := !b
}

invariant true

#gen_spec

open Lean Elab Command in
run_cmd do
  let cmd ← `(command| #model_check compiled { node := Fin 2 } {} (sequential := true))
  let messagesBefore := (← get).messages
  modify fun s => { s with messages := {} }
  withScope (fun scope => { scope with opts := veil.modelChecker.irOnly.set scope.opts true }) do
    elabCommand cmd
  let logged := (← get).messages
  modify fun s => { s with messages := messagesBefore }
  if logged.hasErrors then
    throwError "the IR-only check logged an error:\n{← logged.toList.mapM (·.toString)}"
  let texts ← logged.toList.mapM (·.data.toString)
  let some report := texts.findSome? fun text =>
      text.splitOn "\n" |>.findSome? fun line =>
        match line.splitOn "VEIL_IR_ONLY " with
        | ["", json] => some json
        | _ => none
    | throwError "no VEIL_IR_ONLY line was logged; messages: {texts}"
  let json ← IO.ofExcept (Json.parse report)
  let file := System.FilePath.mk (← IO.ofExcept (json.getObjValAs? String "ir_file"))
  -- One block per declaration, each starting with its name
  let decls := ("\n" ++ (← IO.FS.readFile file)).splitOn "\ndef " |>.drop 1
  for act in ["writeTwo", "stepOrFlip"] do
    let own := decls.filter fun decl =>
      let name := (decl.splitOn " ").headD ""
      (name.splitOn s!"ParametricWriteResult.{act}.ext.extracted").length > 1 &&
        (name.splitOn "_closed").length == 1
    if own.isEmpty then
      throwError "no IR of the action {act} in {file}"
    for decl in own do
      if (decl.splitOn "ctor_1[Except.ok]").length > 1 then
        throwError "{act} constructs its result instead of using a closed constant:\ndef {decl}"

end ParametricWriteResult
