# Ring leader election

The concrete ring stores its elected leaders in a list. The theorem
`RingRef.single_leader_safety` proves that this list has length at most one
in every reachable state. The proof relates list membership to the abstract
ring’s `leader` predicate and uses the abstract invariant that any two leaders
are equal. The refinement relation also rules out duplicate list entries,
which is what turns uniqueness of the leader into a bound on the list’s length.

| File | What it contains |
| --- | --- |
| [RingAbs.lean](RingAbs.lean) | The abstract Veil module. It represents leaders and pending messages as relations, defines `send` and `recv`, and states the single-leader property and its supporting invariants. |
| [RingConc.lean](RingConc.lean) | The concrete Veil module. The order of node IDs in `allNodes` determines who receives the next message. Their numeric order determines which IDs a node forwards. Leaders and messages are stored in lists. |
| [RefinementProof.lean](RefinementProof.lean) | Reopens `RingAbs` and proves `RingAbs.invariants_of_reachable` using `#check_invariants`. It then defines `RingRef.rel` and proves the weak simulation `RingRef.sim`, treating sends as internal and receives as visible. The final theorem is `RingRef.single_leader_safety`. |

To check the proof and both specifications, run this from the repository root.

```sh
lake build Examples.Refinement.Ring.RefinementProof
```
