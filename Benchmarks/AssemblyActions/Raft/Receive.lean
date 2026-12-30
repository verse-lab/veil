module

public import Commit

/-! Policy for a single incoming RPC. The input holds raw message
and recipient fields. The receiver reads the log at the two indices
it needs only after the corresponding length checks. -/

@[expose] public section

namespace RaftReceive
open GenericLace.Native Std.ExtHashMap
open RaftCommit (word position)

structure Data where
  count : Nat
  kind : Nat
  sent : Nat
  sender : Nat
  last : Nat
  index : Nat
  grant : Nat
  prev : Nat
  prior : Nat
  entries : Nat
  first : Nat
  committed : Nat
  success : Nat
  matched : Nat
  current : Nat
  role : Nat
  size : Nat
  tail : Nat
  voted : Nat
  known : Nat
  commit : Nat
  next : Nat
  before : Nat
  after : Nat

structure Fits (d : Data) : Prop where
  count : d.count < 2 ^ 63
  kind : d.kind < 2 ^ 63
  sent : d.sent < 2 ^ 63
  sender : d.sender < 2 ^ 63
  last : d.last < 2 ^ 63
  index : d.index < 2 ^ 63
  grant : d.grant < 2 ^ 63
  prev : d.prev < 2 ^ 63
  prior : d.prior < 2 ^ 63
  entries : d.entries < 2 ^ 63
  first : d.first < 2 ^ 63
  committed : d.committed < 2 ^ 63
  success : d.success < 2 ^ 63
  matched : d.matched < 2 ^ 63
  current : d.current < 2 ^ 63
  role : d.role < 2 ^ 63
  size : d.size < 2 ^ 63
  tail : d.tail < 2 ^ 63
  voted : d.voted < 2 ^ 63
  known : d.known < 2 ^ 63
  commit : d.commit < 2 ^ 63
  next : d.next < 2 ^ 63
  before : d.before < 2 ^ 63
  after : d.after < 2 ^ 63

structure Read (m : Mem 64) (p q log : W) (d : Data) : Prop where
  count : Cell p (word d.count) m
  kind : Cell (p+8) (word d.kind) m
  sent : Cell (p+16) (word d.sent) m
  sender : Cell (p+24) (word d.sender) m
  last : Cell (p+32) (word d.last) m
  index : Cell (p+40) (word d.index) m
  grant : Cell (p+48) (word d.grant) m
  prev : Cell (p+56) (word d.prev) m
  prior : Cell (p+64) (word d.prior) m
  entries : Cell (p+72) (word d.entries) m
  first : Cell (p+80) (word d.first) m
  committed : Cell (p+88) (word d.committed) m
  success : Cell (p+96) (word d.success) m
  matched : Cell (p+104) (word d.matched) m
  current : Cell q (word d.current) m
  role : Cell (q+8) (word d.role) m
  size : Cell (q+16) (word d.size) m
  tail : Cell (q+24) (word d.tail) m
  voted : Cell (q+32) (word d.voted) m
  known : Cell (q+40) (word d.known) m
  commit : Cell (q+48) (word d.commit) m
  next : Cell (q+56) (word d.next) m
  before : d.prev ≠ 0 → ¬ d.size < d.prev → Cell (position log (d.prev-1)) (word d.before) m
  after : d.prev < d.size → Cell (position log d.prev) (word d.after) m

/- Raw delta codes. The second returned word carries the computed
match index for an acknowledgement or next index for a response. -/
namespace Policy

abbrev Delta := Nat × Nat

def disabled : Delta := (0,0)
def upgrade : Delta := (1,0)
def discard : Delta := (2,0)
def deny : Delta := (3,0)
def grant : Delta := (4,0)
def countVote : Delta := (5,0)
def recordVote : Delta := (6,0)
def reject : Delta := (7,0)
def follow : Delta := (8,0)
def confirm (d : Data) : Delta := (9,d.prev+d.entries)
def trim : Delta := (10,0)
def extend : Delta := (11,0)
def ack (d : Data) : Delta := (12,d.matched+1)
def retry (d : Data) : Delta := (13,d.next-1)
def first : Delta := (13,1)

def sameVote (d : Data) := if d.voted = d.sender then grant else deny
def candidate (d : Data) := if d.voted = 0 then grant else sameVote d
def lengthOk (d : Data) := if d.index < d.size then deny else candidate d
def equalTerm (d : Data) := if d.last = d.tail then lengthOk d else deny
def upToDate (d : Data) := if d.tail < d.last then candidate d else equalTerm d
def voteRequest (d : Data) := if d.sent = d.current then upToDate d else deny
def tally (d : Data) := if d.known = 0 then recordVote else countVote
def receivedVote (d : Data) := if d.grant = 0 then discard else tally d
def voteResponse (d : Data) := if d.sent < d.current then discard else receivedVote d

def already (d : Data) := if d.committed = d.commit then confirm d else disabled
def sameEntry (d : Data) := if d.after = d.first then already d else trim
def append (d : Data) := if d.size = d.prev then extend else disabled
def compareEntry (d : Data) := if d.prev < d.size then sameEntry d else append d
def accept (d : Data) := if d.entries = 0 then already d else compareEntry d
def previous (d : Data) := if d.before = d.prior then accept d else reject
def checkPrev (d : Data) := if d.prev = 0 then accept d else previous d
def follower (d : Data) := if d.size < d.prev then reject else checkPrev d
def notFollower (d : Data) := if d.role = 1 then follow else disabled
def process (d : Data) := if d.role = 0 then follower d else notFollower d
def appendRequest (d : Data) := if d.sent < d.current then reject else process d
def retryIndex (d : Data) := if d.next < 2 then first else retry d
def response (d : Data) := if d.success = 0 then retryIndex d else ack d
def appendResponse (d : Data) := if d.sent < d.current then discard else response d

def appendRPC (d : Data) := if d.kind = 2 then appendRequest d else appendResponse d
def other (d : Data) := if d.kind = 1 then voteResponse d else appendRPC d
def dispatch (d : Data) := if d.kind = 0 then voteRequest d else other d
def deliver (d : Data) := if d.current < d.sent then upgrade else dispatch d
def run (d : Data) := if d.count = 0 then disabled else deliver d

end Policy

def words (r : Policy.Delta) := (word r.1, word r.2)

theorem eqWord {x y : Nat} (hx : x < 2^63) (hy : y < 2^63) : word x = word y ↔ x = y := by
  rw [← BitVec.toNat_inj, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

end RaftReceive
