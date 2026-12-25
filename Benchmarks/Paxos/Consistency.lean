module

/-!
Run-time consistency check for three acceptors, four ballots and three values.
Each acceptor has a 16-bit field with one nibble per ballot. The low three
bits of each nibble indicate votes for values 0, 1 and 2. A nonzero result
reports that more than one value has been chosen.
-/

@[expose] public section

namespace PaxosVotes

def check (x : BitVec 64) : BitVec 64 :=
  let b := x >>> 16
  let c := x >>> 32
  let m := ((x &&& b) ||| ((x ||| b) &&& c)) &&& 0xffff
  let pairs := m ||| (m >>> 8)
  let chosen := (pairs ||| (pairs >>> 4)) &&& 7
  chosen &&& (chosen - 1)

end PaxosVotes
