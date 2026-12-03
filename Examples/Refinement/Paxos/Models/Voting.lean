module

public import Examples.Refinement.Paxos.Models.Definitions

/-! Lamport’s Voting specification from the Paxos lecture.

https://github.com/tlaplus/Examples/blob/47b0e2cc0268836b89f5ce451f38e5df5f1cf773/specifications/PaxosHowToWinATuringAward/Voting.tla
-/

open PaxosRefinement

veil module LectureVoting

type acceptor
type ballot
type value
type quorum
param ballotNumber : ballot → Nat
instantiate mem : Membership acceptor quorum

relation votes : acceptor → ballot → value → Bool
function maxBal : acceptor → Option ballot

#gen_state

assumption [quorumIntersection] ∀ q r : quorum, ∃ a : acceptor, a ∈ q ∧ a ∈ r
assumption [ballotNumbersUnique] ∀ b c, ballotNumber b = ballotNumber c → b = c

after_init {
  votes A B V := false
  maxBal A := none
}

ghost relation ChosenAt (b : ballot) (v : value) :=
  ∃ Q : quorum, ∀ a ∈ Q, votes a b v

ghost relation chosen (v : value) := ∃ b, ChosenAt b v

ghost relation CannotVoteAt (a : acceptor) (b : ballot) :=
  ballotRank ballotNumber (some b) < ballotRank ballotNumber (maxBal a) ∧
  DidNotVoteAt votes a b

ghost relation NoneOtherChoosableAt (b : ballot) (v : value) :=
  ∃ Q : quorum, ∀ a ∈ Q, votes a b v ∨ CannotVoteAt a b

ghost relation SafeAt (b : ballot) (v : value) :=
  ∀ c, ballotNumber c < ballotNumber b → NoneOtherChoosableAt c v

action IncreaseMaxBal (a : acceptor) (b : ballot) {
  require ballotRank ballotNumber (maxBal a) < ballotRank ballotNumber (some b)
  maxBal a := some b
}

action VoteFor (a : acceptor) (b : ballot) (v : value) {
  require ballotRank ballotNumber (maxBal a) ≤ ballotRank ballotNumber (some b)
  require DidNotVoteAt votes a b
  require ∀ c w, c ≠ a → votes c b w → w = v
  require ∃ Q : quorum, ShowsSafeAt ballotNumber votes maxBal Q b v
  votes a b v := true
  maxBal a := some b
}

invariant [VotesSafe] ∀ a b v, votes a b v → SafeAt b v
invariant [OneValuePerBallot] ∀ a c b v w, votes a b v → votes c b w → v = w

termination true

#gen_spec

end LectureVoting
