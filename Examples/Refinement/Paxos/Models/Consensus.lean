module

public import Veil

/-! Lamport’s Consensus specification from the Paxos lecture.

https://github.com/tlaplus/Examples/blob/47b0e2cc0268836b89f5ce451f38e5df5f1cf773/specifications/PaxosHowToWinATuringAward/Consensus.tla
-/

veil module LectureConsensus

type value
relation chosen : value → Bool

#gen_state

after_init { chosen V := false }

ghost relation isEmpty := ∀ v, ¬ chosen v

action Choose (v : value) {
  require isEmpty
  chosen V := V = v
}

safety [Inv] ∀ v w, chosen v → chosen w → v = w

termination true

#gen_spec

end LectureConsensus
