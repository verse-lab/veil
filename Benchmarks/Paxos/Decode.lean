module

public import Examples.TLA.Paxos

@[expose] public section
namespace PaxosCertificate

open Veil Paxos

abbrev S (n : Nat) := State (FieldConcreteType (Fin 3) (Fin 3) (MinQuorum (Fin 3)) n
   (OrdList (PaxosMsg (Fin 3) (Fin 3) n)) (OrdList (Fin 3)))

def lane (code ballot : Nat) : Nat := (code >>> (15 * (ballot - 1))) &&& 0x7fff

def proposal (bits : Nat) : Option (Fin 3) :=
  match (bits >>> 10) &&& 3 with
  | 0 => none
  | n + 1 => some (Fin.ofNat 3 n)

/-- Ballots are numbered from 1. A phase 1b response records the previous
vote at the time of the promise. Since an acceptor cannot subsequently vote
in a lower ballot, scanning ballots in increasing order recovers this value
as well as each acceptor's most recent promise and vote. -/
def decode (n code : Nat) : Option (S n) := do
  guard (n ≤ 3 && code >>> (15 * (n + 1)) == 0)
  let mut messages : List (PaxosMsg (Fin 3) (Fin 3) n) := []
  let mut promised : Array (BallotTy n) := #[0, 0, 0]
  let mut voted : Array (BallotTy n) := #[0, 0, 0]
  let mut values : Array (Option (Fin 3)) := #[none, none, none]
  for i in [:n+1] do
    let b := i + 1
    let ballot := Fin.ofNat (n + 2) b
    let bits := lane code b
    if bits == 0 then continue
    guard (bits.testBit 0)
    messages := .phase1a ballot :: messages
    let value := proposal bits
    if let some v := value then
      messages := .phase2a ballot v :: messages
    for a in ([0, 1, 2] : List (Fin 3)) do
      let payload := (bits >>> (1 + 3 * a.val)) &&& 7
      if payload != 0 then
        let prev := payload - 1
        guard (prev == voted[a.val]!.val)
        messages := .phase1b a ballot voted[a.val]! values[a.val]! :: messages
        promised := promised.set! a.val ballot
      if bits.testBit (12 + a.val) then
        let some v := value | none
        messages := .phase2b a ballot v :: messages
        promised := promised.set! a.val ballot
        voted := voted.set! a.val ballot
        values := values.set! a.val value
  let keys : List (Fin 3) := [0, 1, 2]
  return {
    msgs := OrdList.ofList messages
    maxBal := Std.ExtTreeMap.ofList (keys.map fun a => (a, promised[a.val]!))
    maxVBal := Std.ExtTreeMap.ofList (keys.map fun a => (a, voted[a.val]!))
    maxVal := Std.ExtTreeMap.ofList (keys.map fun a => (a, values[a.val]!))
  }

end PaxosCertificate
end
