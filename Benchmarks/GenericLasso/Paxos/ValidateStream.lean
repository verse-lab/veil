module

import SccWalk

-- During validation the table is frozen and the model is fixed for the process.
@[extern "scc_read"] opaque readRank (base i : UInt64) : UInt64
@[extern "scc_witness_edge"] opaque witnessEdge (base i : UInt64) : UInt64
@[extern "paxos_edge"] opaque nextEdge (vertex cursor : UInt64) : UInt64

@[export lean_check_ranks]
def checkRanks (base capacity root : UInt64) : Bool :=
  GenericLasso.SCC.Stream.verify (readRank base) nextEdge capacity.toNat (2^23)
    [(root >>> 3).toNat]

@[export lean_check_walk]
def checkWalk (ptr root split count : UInt64) : Bool :=
  let edges := (List.range count.toNat).map fun i => witnessEdge ptr i.toUInt64
  let x := (root >>> 3).toNat
  GenericLasso.SCC.Stream.verifyWalk nextEdge (2^23) [x] x
    (edges.take split.toNat) (edges.drop split.toNat)

@[extern "lean_paxos_bench"] opaque bench (ballots votes samples : UInt64) : IO Unit

public def main (args : List String) : IO Unit := do
  let [n, votes, samples] := args.map (·.toNat?.getD 0) | throw <| IO.userError "expected ballots votes samples"
  bench n.toUInt64 votes.toUInt64 samples.toUInt64
