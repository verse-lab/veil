import Engine
import Examples.LivenessMC.CAVA_BoolProgs.Simple
import Examples.LivenessMC.CAVA_BoolProgs.Philosophers
import Examples.TLA.Paxos

namespace GenericLace.Instances
open Veil Paxos

#lace_spec simple := BoolProgSimple {} {}
#lace_spec philosophers := BoolProgPhilosophers {} {}
#lace_spec paxosOne := Paxos {
  value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
  maxBallot := 0, MsgSet := OrdList _, AcceptorSet := OrdList _
} {}

/-- After one dequeue per state all edges have been generated. Reporting
success takes another unit of fuel to observe the empty queue. -/
private def completes {ρ σ κ : Type} (m : LaceSpec.Model ρ σ κ) (states edges : Nat) : Bool :=
  letI := m.fingerprint
  letI := m.labels
  let api := reference m
  let ctx := Engine.run (T := m.table) m.params.earlyTerminationConditions api states
  let run := check m api ⟨rfl, fun _ _ => rfl⟩
  (run states).isNone && ctx.log.size == states &&
    ctx.base.statesFound == (api.initial ()).states.length + edges &&
    match run (states + 1) with
    | some (.noViolationFound n .exploredAllReachableStates) => n == states
    | _ => false

#guard completes simple 16 32
#guard completes philosophers 14 27
#guard completes paxosOne 105 373

end GenericLace.Instances
