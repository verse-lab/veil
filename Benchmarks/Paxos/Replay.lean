import Unpack
import OnePass

/-!
For a small certificate, embed the supplied words into this module and use the
compiled Lean evaluator for the closure and completion checks. Each adds
a native evaluation axiom for that instance. The generic proofs are
independent of native evaluation. Their axiom lists are printed separately.

PAXOS_MAX_BALLOT=0 PAXOS_CERTIFICATE=states.bin lake env lean Benchmarks/Paxos/Replay.lean
-/

open Lean Elab Term PaxosCertificate

elab "certificateBound%" : term => do
  let some bound ← IO.getEnv "PAXOS_MAX_BALLOT" | throwError "expected PAXOS_MAX_BALLOT"
  return mkRawNatLit (← readBound bound)

elab "certificateWords%" : term => do
  let some file ← IO.getEnv "PAXOS_CERTIFICATE" | throwError "expected PAXOS_CERTIFICATE"
  let words ← readWords file
  if words.isEmpty then throwError "expected a nonempty Paxos certificate"
  logInfo m!"Checking {words.length} supplied states"
  -- Embed one string to avoid deeply nested literals for large certificates.
  return mkStrLit (String.intercalate " " (words.map toString))

def bound : Nat := certificateBound%
def words : List Nat :=
  (certificateWords%.splitOn " ").map String.toNat!

theorem paxos_safe : (model bound).Safe :=
  validate_sound bound words (by native_decide)

#print bound
#print axioms validate_sound
#print axioms LaceSpec.Model.Safe.no_violation
#print axioms paxos_safe

/-- The inferred completion boundary agrees with sequential Lace for every budget. -/
theorem paxos_result (fuel : Nat) :
    (model bound).check fuel = if words.length < fuel then
      some (.noViolationFound words.length .exploredAllReachableStates) else none :=
  (model bound).result_for_all_fuel words.length
    ((model bound).checkBoundary_sound words.length (by native_decide)) fuel

#print axioms LaceSpec.Model.result_for_all_fuel
#print axioms paxos_result
