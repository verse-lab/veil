import StateModel

/-! Independent differential test. Dump canonical payloads in first-discovery
order using the original enumerable transition system and original equality. -/

namespace RaftNative.Test
open Veil Raft RaftTimeout

local instance : LogSwitch := ⟨false⟩
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000

private def check (n max fuel : Nat) [NeZero n] : IO Unit := do
  let servers := List.finRange n
  let th : Config n := { Server := OrdList.ofList servers, MaxClientRequests := max }
  let model := Raft.enumerableTransitionSystem (Server n) (Members n) serverStates_IndT
      (Messages n) (Voters n) (Elections n) Logs th
  let mut todo := model.initStates.toArray
  let mut seen := Std.HashSet.ofList model.initStates
  for i in [:fuel] do
    if h : i < todo.size then
      let edges := model.tr th todo[i]
      if !edges.failures.isEmpty then throw <| IO.userError "Raft assertion failed"
      for (_,s) in edges.successes do
        if servers.all (fun j => term s j < 3) && !seen.contains s then
          todo := todo.push s
          seen := seen.insert s
    else break
  IO.println s!"run {n} {max} {fuel} {todo.size}"
  for s in todo do
    IO.println <| String.intercalate " " <| (RaftWords.key s).map fun w => toString w.toNat

#eval check 1 1 100
#eval check 1 2 300
#eval check 1 3 1500
#eval check 2 2 2200
#eval check 3 2 90

end RaftNative.Test
