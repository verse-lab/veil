import PassCandidate
import PassSelection
import PassInvariant
import Stem
import Witness
import RootList
import ParentMemory
import Cut
import RecordedInv
import Slices
import Recorded
import Pass
import Counts
import Close

open Lean GenericLasso.Interned in
run_meta do
  for decl in [``Pass.streettRunM_total, ``Counts.streettRunM_count, ``Counts.check_calls,
      ``Counts.candidateRunM_calls, ``Counts.pruneLoopM_calls, ``Close.run_eq_streettPopF,
      ``Close.dfs_close, ``Close.bits_of_inv, ``Close.projected,
      ``Recorded.pop, ``Recorded.pop_top, ``Recorded.preserved, ``Recorded.update, ``Recorded.push,
      ``Recorded.component, ``Recorded.bits, ``Boundary.Slices.cut, ``Boundary.Slices.selected,
      ``Boundary.Slices.dispatch, ``Boundary.Cut.ends, ``Boundary.Cut.split, ``Boundary.Cut.scan,
      ``Boundary.Cut.join, ``Boundary.Start.split_roots, ``Boundary.Start.continuation,
      ``Boundary.Parent.reuse, ``Boundary.Witness.readback, ``Boundary.Witness.stem,
      ``Loop.Invariant.init, ``Loop.Invariant.push, ``Loop.Invariant.bump, ``Loop.Invariant.replace,
      ``Loop.Invariant.parent, ``Loop.Invariant.pop, ``Loop.Invariant.extent,
      ``Loop.Arena.closing_before, ``Loop.Arena.release, ``Loop.live_nodup, ``Loop.found_pop,
      ``Loop.select_pop, ``Loop.Arena.drop_run, ``Loop.Arena.found_run,
      ``Loop.Arena.initial, ``Loop.Arena.candidate_initial] do
    let used ← collectAxioms decl
    unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms in {decl}: {used}"
    IO.println s!"{decl} uses {used}"
