import Examples.TLA.Paxos
import LassoModel

open Veil Paxos

namespace PaxosNative.Test

local instance : LogSwitch := ⟨false⟩

private abbrev Snapshot (a v n : Nat) :=
  Paxos.State (FieldConcreteType (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (OrdList (PaxosMsg (Fin a) (Fin v) n)) (OrdList (Fin a)))

private def put (out : ByteArray) (word : Nat) : ByteArray :=
  Veil.LivenessMC.Assembly.Rows.pushWord out word.toUInt64

/-- Encode the original model independently of the assembly and its C adapter. -/
private def pack {a v n : Nat} [NeZero a] [NeZero v] (s : Snapshot a v n) : ByteArray := Id.run do
  let value := fun x : Option (Fin v) => x.elim 0 (·.val + 1)
  let msgs := TSet.toList (s.msgs : OrdList (PaxosMsg (Fin a) (Fin v) n))
  let size := 8 + 32 * a + 40 * msgs.length
  let mut out := put (ByteArray.emptyWithCapacity size) msgs.length
  for i in List.finRange a do
    out := [i.val, (FinmapLike.get s.maxBal i).val, (FinmapLike.get s.maxVBal i).val,
      value (FinmapLike.get s.maxVal i)].foldl put out
  for msg in msgs do
    let row : List Nat := match msg with
      | .phase1a b => [1, b.val, 0, 0, 0]
      | .phase2a b x => [2, b.val, 0, 0, x.val + 1]
      | .phase1b i b p x => [3, b.val, i.val, p.val, value x]
      | .phase2b i b x => [4, b.val, i.val, 0, x.val + 1]
    out := row.foldl put out
  return out

private def typeOK {a v n : Nat} [NeZero a] [NeZero v] (s : Snapshot a v n) : Bool :=
  let th : Paxos.Theory (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (OrdList (PaxosMsg (Fin a) (Fin v) n)) (OrdList (Fin a)) := {}
  decide (Paxos.TypeOK th s)

private def check (a v n : Nat) [NeZero a] [NeZero v] : IO Unit := do
  let model := Paxos.enumerableTransitionSystem (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (OrdList (PaxosMsg (Fin a) (Fin v) n)) (OrdList (Fin a)) {}
  let expand := LassoModel.step a.toUInt64 v.toUInt64 n.toUInt64
  let [init] := model.initStates | throw <| IO.userError "expected one Paxos initial state"
  unless LassoModel.initial a.toUInt64 v.toUInt64 n.toUInt64 == pack init do
    throw <| IO.userError "Paxos initial state mismatch"
  let bad := { init with maxVBal := FinmapLike.insert (0 : Fin a) (1 : BallotTy n) init.maxVBal }
  if typeOK bad || (expand (pack bad)).1 then
    throw <| IO.userError "Paxos accepted maxVBal above maxBal"
  let mut todo := model.initStates.toArray
  let mut seen := Std.HashSet.ofList model.initStates
  let mut count := 0
  let mut i := 0
  repeat
    if h : i < todo.size then
      let s := todo[i]
      let edges := model.tr {} s
      let (ok, children) := expand (pack s)
      unless ok == typeOK s && edges.failures.isEmpty && children.size == edges.successes.length do
        throw <| IO.userError s!"Paxos verdict or successor count mismatch at state {i}"
      for (_, t) in edges.successes, child in children, j in [:children.size] do
        unless child == pack t do
          throw <| IO.userError s!"Paxos successor {j} mismatch at state {i}"
        if !seen.contains t then
          todo := todo.push t
          seen := seen.insert t
      count := count + children.size
      i := i + 1
    else break
  for leanSearch in [true, false] do
    let result ← LassoModel.check a.toUInt64 v.toUInt64 n.toUInt64 leanSearch
    let .empty explored := result | throw <| IO.userError "Unexpected TypeOK counterexample"
    unless explored == i do
      throw <| IO.userError s!"Lasso checked {explored} states, expected {i}"
  IO.println s!"Paxos ({a}, {v}, {n}) matched {i} states and {count} ordered successors"

end PaxosNative.Test

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--full"] do
    throw <| IO.userError "usage: LassoTest [--full]"
  PaxosNative.Test.check 1 1 0
  PaxosNative.Test.check 2 2 0
  PaxosNative.Test.check 3 2 0
  PaxosNative.Test.check 4 2 0
  PaxosNative.Test.check 5 1 0
  PaxosNative.Test.check 3 2 1
  if args == ["--full"] then
    PaxosNative.Test.check 3 3 2
