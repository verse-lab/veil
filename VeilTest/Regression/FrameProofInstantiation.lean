module
public import Veil

public section

/-! Frame proofs on VCs stated on a `prove_on_instantiation` instantiation:
the frame witness must have the registered (instantiated) VC's type. -/

class FrameSeq (seq : Type) (elem : outParam Type) where
  sempty : seq
  slen : seq → Int
  ssnoc : seq → elem → seq
  slen_nonneg : ∀ s, 0 ≤ slen s

instance {α : Type} : FrameSeq (List α) α where
  sempty := []
  slen l := l.length
  ssnoc l e := l ++ [e]
  slen_nonneg l := by simp

veil module FrameProofInstantiation

type node
type msgq
instantiate sq : FrameSeq msgq node
open FrameSeq

individual q : msgq
individual counter : Nat
relation sent : node → Bool

#gen_state

prove_on_instantiation { msgq := List node }

after_init { q := sempty; counter := 0; sent N := false }
action send (n : node) { sent n := true }
action bump { counter := counter + 1 }
invariant [q_nonneg] 0 ≤ slen q
invariant [counter_nonneg] 0 ≤ counter

#gen_spec

open Lean Veil in
run_cmd do
  let mgr ← Verifier.readVCManager
  for name in [`send_q_nonneg, `send_counter_nonneg, `bump_q_nonneg] do
    let some vc := mgr.nodes.valuesArray.find? (·.name == name) | throwError "missing {name}"
    unless vc.dischargers[0]?.any (·.id.name.toString.endsWith "_FRAME") do
      throwError "no frame discharger first for {name}"

-- Each frame witness must prove the VC as registered (on the instantiation):
-- add it as a theorem with that statement.
open Lean Elab Command Veil in
run_cmd do
  let results ← Verifier.waitFilteredSync VCMetadata.isInduction
  -- `send` leaves `q` and `counter` unchanged; `bump` leaves `q` unchanged.
  for name in [`send_q_nonneg, `send_counter_nonneg, `bump_q_nonneg] do
    let some vc := results.vcs.find? (·.name == name) | throwError "missing {name}"
    let some first := vc.timing.dischargers[0]? | throwError "no dischargers for {name}"
    unless first.result.any (·.isSuccessful) && !vc.proofHasSorry do
      throwError "frame did not prove {name}"
    let some (.proven (some proof) ..) := first.result | throwError "missing proof for {name}"
    let mgr ← Verifier.readVCManager
    let statement ← liftTermElabM mgr.nodes[vc.id]!.toVCStatement.type
    liftCoreM <| addDecl (.thmDecl {
      name := (← getCurrNamespace) ++ name, levelParams := [], «type» := statement, value := proof })

end FrameProofInstantiation
