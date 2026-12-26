import Deep

/-! Test the actual bytes returned by fifo-run.c --deep, independently
of the theorem relating the linked code to the model. -/

open GenericLace.Native

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected deep.words")
  let text ← IO.FS.readFile file
  let some (code :: bad :: data) := (text.trimAscii.toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid trace dump")
  unless data.length == 16 && (code :: bad :: data).all (· < 2^64) do
    throw (IO.userError "invalid output words")
  let words := data.toArray
  let marks : Marks := fun k =>
    if k.toNat ≥ 128 && k.toNat % 8 == 0 then
      .ofNat 64 (words[k.toNat / 8 - 16]?.getD 0)
    else 0
  let out : Output := ⟨code, .ofNat 64 bad, marks⟩
  -- This file is an external test input. Reject cycles before calling
  -- retrace, whose termination proof applies to verified executions.
  let mut key := out.bad
  for _ in [:words.size] do
    key := .ofNat 64 ((marks key).toNat / 2^24)
    if key == 0 then break
  unless key == 0 do throw (IO.userError "cyclic predecessor chain")
  let result := decode Deep.model 2 out
  unless Deep.expected result do throw (IO.userError "incorrect decoded counterexample")
  if let some (.foundViolation k reason (some t) picks) := result then
    IO.println s!"{file} recovered {repr reason} at {k} with {t.steps.size} steps and {repr picks.initialState}"
