module

public import Veil

@[expose] public section

namespace PaxosRefinement

@[reducible] def ballotRank (ballotNumber : ballot → Nat) (b : Option ballot) : Nat :=
  match b with
  | none => 0
  | some n => ballotNumber n + 1

abbrev DidNotVoteAt (votes : acceptor → ballot → value → Bool)
    (a : acceptor) (b : ballot) : Prop :=
  ∀ v, ¬ votes a b v

abbrev ShowsSafeAt [Membership acceptor quorum] (ballotNumber : ballot → Nat)
    (votes : acceptor → ballot → value → Bool) (maxBal : acceptor → Option ballot)
    (Q : quorum) (b : ballot) (v : value) : Prop :=
  (∀ a ∈ Q, ballotRank ballotNumber (some b) ≤ ballotRank ballotNumber (maxBal a)) ∧
  ∃ c : Option ballot,
    ballotRank ballotNumber c < ballotRank ballotNumber (some b) ∧
    (∀ n, c = some n → ∃ a ∈ Q, votes a n v) ∧
    (∀ d, ballotRank ballotNumber c < ballotRank ballotNumber (some d) →
      ballotNumber d < ballotNumber b → ∀ a ∈ Q, DidNotVoteAt votes a d)

end PaxosRefinement

end
