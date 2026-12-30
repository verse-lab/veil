import Examples.TLA.Paxos

open Veil Paxos

namespace PaxosNative.Test
local instance : LogSwitch := ⟨false⟩

private def count (a v n : Nat) [NeZero a] [NeZero v] : Nat := Id.run do
  let model := Paxos.enumerableTransitionSystem (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (OrdList (PaxosMsg (Fin a) (Fin v) n)) (OrdList (Fin a)) {}
  let mut todo := model.initStates.toArray
  let mut seen := Std.HashSet.ofList model.initStates
  for i in [:10000] do
    if h : i < todo.size then
      let edges := model.tr {} todo[i]
      if !edges.failures.isEmpty then return 0
      for (_,s) in edges.successes do
        if !seen.contains s then
          todo := todo.push s
          seen := seen.insert s
    else
      return seen.size
  return 0

#eval count 1 1 0
#eval count 2 2 0
#eval count 3 2 0
#eval count 3 2 1

end PaxosNative.Test
