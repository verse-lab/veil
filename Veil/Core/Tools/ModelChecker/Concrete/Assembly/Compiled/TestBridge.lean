module

/-! Native FIFO tests independent of model elaboration or a Kraken build. -/

public section

@[extern "veil_lace_compiled"]
opaque search (roots : Array Nat) (expand : Nat → IO (Option (Array Nat))) : IO (Nat × Array Nat)

@[extern "veil_lace_test_arena"]
opaque testArena (expand : Nat → IO (Option (Array Nat))) : IO Nat

private def expect (ok : Bool) (what : String) : IO Unit := unless ok do throw (IO.userError what)

def main : IO Unit := do
  let capacity ← testArena fun k => pure (some #[k, k+1])
  expect (capacity > 0) "Invalid arena"
  let empty ← search #[] fun _ => throw (IO.userError "Unexpected expansion")
  expect (empty == (2, #[])) "Empty input"
  -- The FIFO visits distinct initial states in reverse order. Markers
  -- refer to the first occurrence of each state in the original input.
  let calls ← IO.mkRef #[]
  let failure ← search #[1,1,2,2] fun k => do
    calls.modify (·.push k)
    return if k == 2 then some #[2,3,3] else if k == 3 then none else some #[1]
  expect ((← calls.get) == #[2,1,3]) "Order or duplicate suppression"
  expect (failure == (1, #[1,2])) "Incorrect success index or root index"
  -- The second expansion borrows the same array. The first occurrence
  -- of ID 3 is at index 5 when repeated entries are counted.
  let shared := #[1,1,1,2,2,3]
  let reused ← search #[1] fun k => pure (if k == 3 then none else some shared)
  expect (reused == (1, #[5,0]) && shared == #[1,1,1,2,2,3]) "Shared row or duplicate index"
  let exhausted ← search #[1] fun k => pure (some (if k == 1 then #[1,2,3] else #[]))
  expect (exhausted == (5, #[])) "Empty successor row"
  let deep ← search #[1] fun k => do
    return if k < 10000 then some #[k,k+1,k+1] else none
  expect (deep == (1, (Array.replicate 9999 1).push 0)) "Long failure path"
  let wide ← search #[1] fun k => do
    return if k < 10000 then some #[k*2,k*2+1] else some #[1]
  expect (wide == (20001, #[])) "Breadth-first count"
  let malformed ← try
    discard <| search #[0] fun _ => pure none
    pure false
  catch _ => pure true
  expect malformed "Accepted reserved ID zero"
  -- The assembly fast path may only read validated small nonzero IDs.
  for bad in #[0, 3, 2^64] do
    let invalid ← try
      discard <| search #[1] fun _ => pure (some #[1, bad])
      pure false
    catch e => pure (e.toString == "Invalid interned Lace state ID")
    expect invalid s!"Accepted invalid successor ID {bad}"
  let raised ← try
    discard <| search #[1] fun k => do
      if k == 1 then return some #[1,2]
      throw (IO.userError "callback failed")
    pure false
  catch e => pure (e.toString == "callback failed")
  expect raised "Lost callback exception"
  IO.println s!"FIFO tests passed. Checked arena boundary at ID {capacity}."
