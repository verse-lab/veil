module
public import Veil

/-! `frameReads?`: a clause that uses a ghost definition reads only the fields that definition
reads, recursively; a use whose read set is not known still reads every field passed. -/

veil module FrameGhostReads

type node
type entry
individual counter : Nat
relation live : node → Bool
relation hist : entry → Bool
individual other : Nat

ghost relation inHist (r : entry) := hist r
ghost relation inHist2 (r : entry) := inHist r
ghost relation liveOrHist (n : node) (r : entry) := live n ∨ inHist r

after_init { counter := 0; live N := false; hist R := false; other := 0 }
action bump { counter := counter + 1 }
action mark (n : node) { live n := true }
invariant [plain] counter ≤ counter
invariant [viaField] hist R → hist R
invariant [viaGhost] inHist R → hist R
invariant [viaNested] inHist2 R → hist R
invariant [viaTwo] liveOrHist N R → live N ∨ hist R

#gen_spec

-- The fields each clause reads, by name.
open Lean Elab Command Veil in
meta def readsOf (c : Name) (fuel : Nat := 16) : CommandElabM (Option (List Name)) := do
  let mod ← getCurrentModule
  let nf := mod.mutableComponents.size
  let names := mod.mutableComponents.map (·.name)
  let some used := frameReadsWithFuel? (← getEnv) (`FrameGhostReads ++ c) (mod.immutableComponents.size + nf) fuel
    | return none
  return some <| (List.range nf).filter (fun j => used.contains (nf - 1 - j)) |>.map (names[·]!)

open Lean Elab Command Veil in
run_cmd do
  for (c, expected) in [(`plain, [`counter]), (`viaField, [`hist]),
      -- A ghost relation reads what its body reads; one that calls another, what that one reads.
      (`viaGhost, [`hist]), (`viaNested, [`hist]), (`viaTwo, [`live, `hist])] do
    let actual ← readsOf c
    unless actual == some expected do throwError "{c} reads {actual}, expected {expected}"
  -- Past the fuel, a ghost use is not looked into: it reads every field passed to it.
  let all := [`counter, `live, `hist, `other]
  for c in [`viaGhost, `viaNested] do
    let actual ← readsOf c (fuel := 0)
    unless actual == some all do throwError "{c} at fuel 0 reads {actual}, expected every field"
  -- No `LocalRProp` instance: no read set, so the clause is never framed.
  unless (← readsOf `noSuchClause) == none do throwError "a missing clause has a read set"

-- The frame attempt is made for a ghost-using clause whose fields the action leaves alone, and not
-- for one it changes: `mark` writes `live` only.
open Lean Veil in
run_cmd do
  let mgr ← Verifier.readVCManager
  for (name, framed) in [(`mark_viaGhost, true), (`mark_viaNested, true), (`bump_viaGhost, true),
      (`mark_viaTwo, false), (`bump_plain, false)] do
    let some vc := mgr.nodes.valuesArray.find? (·.name == name) | throwError "missing {name}"
    let names := vc.dischargers.map fun d => (d.id.name.toString.splitOn "_").getLast!
    unless names.contains "FRAME" == framed do throwError "unexpected dischargers {names} for {name}"

open Lean Elab Command Veil in
run_cmd do
  let results ← Verifier.waitFilteredSync VCMetadata.isInduction
  for name in [`mark_viaGhost, `mark_viaNested, `bump_viaGhost] do
    let some vc := results.vcs.find? (·.name == name) | throwError "missing {name}"
    unless vc.status.any (·.kindString == "proven") && vc.timing.dischargers[0]!.result.any (·.isSuccessful) do
      throwError "{name} not proved by its frame attempt"

end FrameGhostReads
