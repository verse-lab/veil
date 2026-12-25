import Closure
import Decode

/-!
Decode a native certificate into ordinary Paxos states. The proof checks closure
using Veil's own actions on those states. Even a bug in this decoder cannot make
an unsafe model pass the mathematical check.
-/

namespace PaxosCertificate

open Veil Paxos LaceSpec

section
variable (n : Nat)
#lace_spec model := Paxos {
  value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
  maxBallot := n, MsgSet := OrdList _, AcceptorSet := OrdList _
} {}
end

/-- Accept only completely decoded certificates that pass the generic checker. -/
def validate (n : Nat) (words : List Nat) : Bool :=
  match words.mapM (decode n) with
  | some states => (model n).checkClosure states
  | none => false

theorem validate_sound (n : Nat) (words : List Nat) (h : validate n words = true) :
    (model n).Safe := by
  unfold validate at h
  split at h
  · exact (model n).checkClosure_sound _ h
  · contradiction

def readBound (bound : String) : IO Nat := do
  let some n := bound.toNat? | throw <| IO.userError "expected a numeric ballot bound"
  unless n ≤ 3 do throw <| IO.userError "expected MAX_BALLOT in 0..3"
  return n

def readWords (file : System.FilePath) : IO (List Nat) := do
  let bytes ← IO.FS.readBinFile file
  unless bytes.size % 8 == 0 do throw <| IO.userError "partial packed word"
  return List.ofFn (n := bytes.size / 8) fun i =>
    (bytes.extract (8*i.val) (8*i.val+8)).toUInt64LE!.toNat

end PaxosCertificate

def main (args : List String) : IO Unit := do
  let [bound, file] := args | throw <| IO.userError "expected MAX_BALLOT FILE"
  let n ← PaxosCertificate.readBound bound
  let words ← PaxosCertificate.readWords file
  unless PaxosCertificate.validate n words do throw <| IO.userError "invalid Paxos certificate"
  IO.println s!"Paxos closure checked for maxBallot={n} using {words.length} supplied states"
