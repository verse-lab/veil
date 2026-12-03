module

public import Examples.Refinement.Paxos.Models.Definitions

/-! Lamport’s Paxos specification from the Paxos lecture.

https://github.com/tlaplus/Examples/blob/47b0e2cc0268836b89f5ce451f38e5df5f1cf773/specifications/PaxosHowToWinATuringAward/Paxos.tla
-/

@[expose] public section

namespace PaxosRefinement

@[veil_decl]
inductive Message (acceptor ballot value : Type) where
  | phase1a (bal : ballot)
  | phase1b (acc : acceptor) (bal : ballot) (mbal : Option ballot) (mval : Option value)
  | phase2a (bal : ballot) (val : value)
  | phase2b (acc : acceptor) (bal : ballot) (val : value)
deriving Veil.Enumeration

end PaxosRefinement

end

open PaxosRefinement

veil module LecturePaxos

type acceptor
type ballot
type value
type quorum
param ballotNumber : ballot → Nat
instantiate mem : Membership acceptor quorum

function maxBal : acceptor → Option ballot
function maxVBal : acceptor → Option ballot
function maxVal : acceptor → Option value
relation msgs : Message acceptor ballot value → Bool

#gen_state

assumption [quorumIntersection] ∀ q r : quorum, ∃ a : acceptor, a ∈ q ∧ a ∈ r
assumption [ballotNumbersUnique] ∀ b c, ballotNumber b = ballotNumber c → b = c

after_init {
  maxBal A := none
  maxVBal A := none
  maxVal A := none
  msgs M := false
}

ghost relation votes (a : acceptor) (b : ballot) (v : value) := msgs (.phase2b a b v)

procedure Send (m : Message acceptor ballot value) {
  msgs m := true
}

action Phase1a (b : ballot) {
  Send (.phase1a b)
}

action Phase1b (a : acceptor) {
  let b ← pick ballot
  assume msgs (.phase1a b) ∧
    ballotRank ballotNumber (maxBal a) < ballotRank ballotNumber (some b)
  Send (.phase1b a b (maxVBal a) (maxVal a))
  maxBal a := some b
}

-- Membership in the two sets of 1b messages used by Phase2a.
ghost relation Q1b (Q : quorum) (b : ballot) (a : acceptor)
    (c : Option ballot) (w : Option value) :=
  a ∈ Q ∧ msgs (.phase1b a b c w)

ghost relation Q1bv (Q : quorum) (b : ballot) (a : acceptor)
    (c : ballot) (w : Option value) :=
  Q1b Q b a (some c) w

action Phase2a (b : ballot) (v : value) {
  require ¬ ∃ w, msgs (.phase2a b w)
  let Q ← pick quorum
  assume ∀ a ∈ Q, ∃ c w, Q1b Q b a c w
  require (¬ ∃ a c w, Q1bv Q b a c w) ∨
    (∃ a c, Q1bv Q b a c (some v) ∧
      ∀ a' c' w, Q1bv Q b a' c' w → ballotNumber c' ≤ ballotNumber c)
  Send (.phase2a b v)
}

action Phase2b (a : acceptor) {
  let b ← pick ballot
  let v ← pick value
  assume msgs (.phase2a b v) ∧
    ballotRank ballotNumber (maxBal a) ≤ ballotRank ballotNumber (some b)
  maxBal a := some b
  maxVBal a := some b
  maxVal a := some v
  Send (.phase2b a b v)
}

invariant [maxBalGeMaxVBal]
  ∀ a, ballotRank ballotNumber (maxVBal a) ≤ ballotRank ballotNumber (maxBal a)
invariant [maxValMatchesVote]
  ∀ a, (maxVBal a = none → maxVal a = none) ∧
    ∀ b, maxVBal a = some b → ∃ v, maxVal a = some v ∧ votes a b v
invariant [phase1bSound]
  ∀ a b c w, msgs (.phase1b a b c w) →
    ballotRank ballotNumber (some b) ≤ ballotRank ballotNumber (maxBal a) ∧
    ∀ n, c = some n → ∃ v, w = some v ∧ votes a n v
invariant [phase2aSafe]
  ∀ b v, msgs (.phase2a b v) → ∃ Q : quorum,
    ShowsSafeAt ballotNumber (fun a c w => msgs (.phase2b a c w)) maxBal Q b v
invariant [phase2aUnique]
  ∀ b v w, msgs (.phase2a b v) → msgs (.phase2a b w) → v = w
invariant [phase2bSound]
  ∀ a b v, votes a b v →
    ballotRank ballotNumber (some b) ≤ ballotRank ballotNumber (maxVBal a) ∧
    msgs (.phase2a b v)

-- Make #model_check report any reachable state with no enabled action as a deadlock,
-- matching TLC’s default in MCPaxosTiny.cfg.
termination false

#gen_spec

end LecturePaxos
