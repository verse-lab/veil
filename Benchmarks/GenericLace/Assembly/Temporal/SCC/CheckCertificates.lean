import SccVerified

open GenericLasso.SCC.Stream

def a : Nat := 16000000
def b : Nat := 16000001
def c : Nat := 16000002
def key (x : Nat) := x.toUInt64 <<< 3
def e0 := key b
def e1 := key c ||| 0x08000000
def e2 := key b ||| 0x10000000
def extra := key b ||| 0x18000000
def next : Next := fun k i =>
  if k == key a then
    if i == 0 then e0 else 0
  else if k == key b then
    if i == 0 then e1 else if i == 1 then extra else if i == 3 then e0 else 0
  else if k == key c then
    if i == 0 then e2 else 0
  else 0

-- Two loop edges cover the two required marks separately.
example : verifyWalk next 4 [a, b] a [e0] [e1, e2] = true := by decide +kernel
example : verifyWalk next 4 [b] b [] [e1, e2] = true := by decide +kernel
-- Returning to the anchor is mandatory.
example : verifyWalk next 4 [a] a [e0] [e1] = false := by decide +kernel
example : verifyWalk next 4 [a] a [e0] [] = false := by decide +kernel
-- Marks on the stem do not count.
example : verifyWalk next 4 [a] a [e0] [extra] = false := by decide +kernel
-- A match after the first zero terminator is invalid.
example : verifyWalk next 4 [a] a [e0] [e0] = false := by decide +kernel
-- Wrong root, exhausted budget, and tampering with a missing bit.
example : verifyWalk next 4 [a] b [] [e1, e2] = false := by decide +kernel
example : verifyWalk next 0 [a] a [e0] [e1, e2] = false := by decide +kernel
example : verifyWalk next 4 [a] a [e0] [key c, e2] = false := by decide +kernel
-- Even if present in the stream, malformed packed words are invalid.
example : verifyWalk (fun _ _ => key a ||| 1) 1 [a] a [] [key a ||| 1] = false := by decide +kernel
example : verifyWalk (fun _ _ => 0) 1 [a] a [] [0] = false := by decide +kernel

-- Nontrivial SCC on 2 and 3. Every internal edge lacks mark zero.
def graph : Next := fun k i =>
  if i != 0 then 0
  else if k == key 1 then key 2
  else if k == key 2 then key 3 ||| 0x08000000
  else if k == key 3 then key 2 ||| 0x18000000
  else 0

def certificate : Read := fun x => if x == 1 then 6 else if x == 0 then 0 else 0x08000005

example : verify certificate graph 4 2 [1, 2, 1] = true := by decide +kernel
example : verify certificate graph 3 2 [1] = false := by decide +kernel
example : verify certificate graph 4 1 [1] = false := by decide +kernel
example : verify certificate graph 4 2 [0] = false := by decide +kernel
example : verify (fun x => if x == 3 then 0 else certificate x) graph 4 2 [1] = false := by
  decide +kernel
example : verify (fun _ => 5) graph 4 2 [1] = false := by decide +kernel
example : verify (fun _ => 0x10000005) graph 4 2 [2] = false := by decide +kernel
example : verify (fun x => if x == 3 then 0x18000005 else certificate x) graph 4 2 [1] = false := by
  decide +kernel
