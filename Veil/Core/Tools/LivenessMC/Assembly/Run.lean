import Common
import LassoBridge

open Lean LassoTarget GenericLasso

/-- Only use this runner after checking the linked symbol in the loaded library. -/
def invoke (key index : Word) : Word :=
  (lassoNext (.ofBitVec key) (.ofBitVec index)).toBitVec

def main : IO Unit := do
  letI := model.stateJson
  let actions := decodeActions Submission.pack Submission.unpack invoke
  match model.checkWith actions with
  | .error names =>
    IO.println (Json.mkObj [("assumption_failure", toJson names)]).compress
  | .ok results =>
    for (name, result) in results do
      let record := match result with
        | .empty n => Json.mkObj [("property", toJson name), ("verdict", "holds"),
            ("explored_states", toJson n)]
        | .nonEmpty stem loop => Json.mkObj [("property", toJson name), ("verdict", "fails"),
            ("stem", toJson stem), ("loop", toJson loop)]
      IO.println record.compress
