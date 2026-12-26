import Predicates
import EndToEnd
import DfsBridge
import LassoBridge

open Lean LassoTarget GenericLasso

/-- Only use this runner after checking the linked symbol in the loaded library. -/
def invoke (key index : Word) : Word :=
  (lassoNext (.ofBitVec key) (.ofBitVec index)).toBitVec

def main : IO Unit := do
  letI := model.stateJson
  let actions := decodeActions Submission.pack Submission.unpack invoke
  let predicates : GenericLasso.Interned.Labels model.State model.Label :=
    ⟨Submission.pack, Submission.packEdge, Submission.query,
      fun k i => (nativeLabel (.ofBitVec k) (.ofBitVec i)).toBitVec⟩
  let driver := GenericLasso.Interned.fairDfsWith (@nativeDfs) nativeMix (τ := GenericLasso.Interned.Table model)
  match GenericLasso.Interned.solve model driver predicates actions with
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
