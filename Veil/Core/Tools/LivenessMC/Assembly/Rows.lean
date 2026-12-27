module

public import Veil.Core.Tools.LivenessMC.Runtime
public import Veil.Core.Tools.LivenessMC.Assembly.Expansion
public import Veil.Core.Tools.LivenessMC.Assembly.Packed
import Std.Data.DHashMap.Internal.Index

/-!
The assembly checker requests one expansion at a time. System IDs are shared
across the pruning branches, as in `InternNat.check`. A pruning search passes
each pair of system and automaton IDs directly to the native search. Only
the crossing route needs to assign IDs to arbitrary latched states.
-/

public section
namespace Veil.LivenessMC.Assembly
open Lasso
open Lasso.InternNat (IdTable Vertex)

/-- Native entry point for one search or one dispatch by lasso_branches. -/
abbrev Invoke := Array UInt64 → (ByteArray → IO ByteArray) → IO (Array UInt64)

namespace Rows

abbrev Words := Array UInt64

/-- Fold over the set directly, avoiding a list allocation per product edge. -/
def packMarks (marks : Std.HashSet Nat) : Nat :=
  if marks.isEmpty then 0 else marks.fold (init := 0) fun bits i => bits ||| (1 <<< i)

theorem marksToBitmask_eq : marksToBitmask = packMarks := by
  funext marks
  unfold packMarks marksToBitmask
  split
  · rename_i h
    rw [← Std.HashSet.isEmpty_toList] at h
    simp [List.isEmpty_iff.mp h]
  · exact Std.HashSet.fold_eq_foldl_toList.symm

attribute [local csimp] marksToBitmask_eq

/-- Only the accepted component uses a snapshot. All reconstruction and
validation queries are read-only, including those for a candidate's stem. -/
structure Snapshot (V : Type) where
  count : Nat
  ambient : V → Array V
  cycle : V → Array (V × Nat)
  checkEdge : V → V → Bool → Words

structure Task (V τ : Type) where
  mode : UInt64
  count : Nat
  options : Nat := 0
  groups : Nat := 0
  spec : Words := #[]
  roots : List V
  expand : τ → V → Nat → Row V × τ
  snapshot : τ → Nat → Nat → (V → Bool) → Snapshot V

variable {V τ : Type} [BEq V] [Hashable V]

/-- The pruning route already has machine-sized keys. Crossing can have
arbitrary Lean states, so it still needs a table for each native search. -/
private inductive Keys (V : Type) [BEq V] [Hashable V] where
  | pairs (h : V = Vertex)
  | numbered (ids : IdTable V)

private def Keys.width (keys : Keys V) : Nat :=
  match keys with
  | .pairs _ => 2
  | .numbered _ => 1

private def tooLarge := "Lasso assembly requires vertex IDs that fit in 64 bits"

@[inline] private def fits (v : Vertex) : Bool :=
  v.1.toUInt64.toNat == v.1 && v.2.toUInt64.toNat == v.2

@[inline] private def pushPair (words : Words) (v : Vertex) : Words :=
  (words.push v.1.toUInt64).push v.2.toUInt64

@[inline] private def pushHash (words : Words) (v : V) : Words :=
  words.push (Std.DHashMap.Internal.scrambleHash (hash v))

@[inline] private def Keys.read (keys : Keys V) (word : Nat → UInt64) (i : Nat) : IO V := do
  match keys with
  | .pairs h => return cast h.symm ((word i).toNat, (word (i+1)).toNat)
  | .numbered ids =>
    let some v := ids.states[(word i).toNat]?
      | throw <| IO.userError "Lasso assembly returned an unknown product vertex"
    return v

@[inline] private def pushVertex (a : ByteArray) (v : Vertex) : ByteArray :=
  pushWord (pushWord a v.1.toUInt64) v.2.toUInt64

@[inline] private def pushEdge (a : ByteArray) (v : V) (options : Nat) (marks : Std.HashSet Nat) :=
  let a := pushWord a (Std.DHashMap.Internal.scrambleHash (hash v))
  pushWord (pushWord a options.toUInt64) (marksToBitmask marks).toUInt64

private def Keys.write (keys : Keys V) (words : ByteArray) (v : V) (skipUnknown := false) : IO ByteArray := do
  match keys with
  | .pairs h =>
    let v := cast h v
    unless fits v do throw <| IO.userError tooLarge
    return pushVertex words v
  | .numbered ids =>
    if let some id := ids.ids[v]? then return pushWord words id.toUInt64
    if skipUnknown then return words
    throw <| IO.userError "Lasso assembly lost a witness vertex"

private def config (task : Task V τ) (keys : Keys V) : IO (Words × Keys V) := do
  if task.count ≥ 64 then
    throw <| IO.userError s!"Lasso assembly requires fewer than 64 search marks, got {task.count}"
  unless (task.mode == 4) == (keys.width == 2) do
    throw <| IO.userError "Lasso assembly descriptor and vertex keys disagree"
  let cycle := if task.mode == 4 then (1 : UInt64) <<< task.count.toUInt64 else 0
  let mut words := #[task.mode, task.count.toUInt64, cycle, task.options.toUInt64, task.groups.toUInt64,
    ((1 <<< task.options) - 1 : Nat).toUInt64, task.spec.size.toUInt64] ++ task.spec
  match keys with
  | .pairs h =>
    for root in task.roots do
      let root := cast h root
      unless fits root do throw <| IO.userError tooLarge
      words := pushHash (pushPair words root) root
    return (words, .pairs h)
  | .numbered ids =>
    let mut vertices := ids
    for root in task.roots do
      let (id, updated) := vertices.intern root
      vertices := updated
      words := pushHash (words.push id.toUInt64) root
    return (words, .numbered vertices)

/-- Successors retain their original multiplicity and order. The linked
controller filters to the candidate after receiving this row. Dispatch on
the representation once per expansion, outside the successor loop. -/
private def expand (task : Task V τ) (request : ByteArray) (db : Keys V × τ) :
    Except String ByteArray × (Keys V × τ) := Id.run do
  let (keys, state) := db
  match keys with
  | .pairs h =>
    let source := ((readWord request 1).toNat, (readWord request 2).toNat)
    let ((targets, marks, options), state) :=
      task.expand state (cast h.symm source) (readWord request 3).toNat
    let mut words := ByteArray.emptyWithCapacity (targets.size * 40)
    for dst in targets, ms in marks, i in [:targets.size] do
      let dst := cast h dst
      unless fits dst do return (.error tooLarge, .pairs h, state)
      let head := pushVertex words dst
      words := pushEdge head dst (options.getD i 0) ms
    return (.ok words, .pairs h, state)
  | .numbered vertices =>
    let some v := vertices.states[(readWord request 1).toNat]?
      | return (.error "Lasso assembly requested an unknown source", .numbered vertices, state)
    let ((targets, marks, options), state) := task.expand state v (readWord request 2).toNat
    let mut ids := vertices
    let mut words := ByteArray.emptyWithCapacity (targets.size * 32)
    for dst in targets, ms in marks, i in [:targets.size] do
      let (id, updated) := ids.intern dst
      ids := updated
      let head := pushWord words id.toUInt64
      words := pushEdge head dst (options.getD i 0) ms
    return (.ok words, .numbered ids, state)

/-- Freeze the graph at a hit. Streett and Dijkstra use different initial
hash set capacities when materializing the SCC, which affects root order. -/
private def prepare (task : Task V τ) (keys : Keys V) (state : τ) (request : ByteArray) :
    IO (ByteArray × Snapshot V) := do
  let width := keys.width
  let start := 3 + width -- tag, committed, selected and anchor
  let size := (request.size / 8 - start) / width
  let mut component := Std.HashSet.emptyWithCapacity (if task.mode == 4 then size else 0)
  for i in [:size] do
    component := component.insert (← keys.read (readWord request) (start + width * i))
  let snapshot := task.snapshot state (readWord request 1).toNat (readWord request 2).toNat component.contains
  let mut roots := pushWord (ByteArray.emptyWithCapacity (8 * (1 + width * size))) snapshot.count.toUInt64
  for v in component.toList do
    roots ← keys.write roots v
  return (roots, snapshot)

private def path (keys : Keys V) (snapshot : Snapshot V) (request : ByteArray) : IO ByteArray := do
  let source ← keys.read (readWord request) 1
  match readWord request 0 with
  | 2 =>
    let mut row := ByteArray.empty
    for (dst, marks) in snapshot.cycle source do
      row := pushWord (pushWord (← keys.write row dst) marks.toUInt64) (marks >>> 64).toUInt64
    return row
  | 3 =>
    let mut row := ByteArray.empty
    for dst in snapshot.ambient source do
      row ← keys.write row dst (skipUnknown := true)
    return row
  | 4 =>
    let target ← keys.read (readWord request) (1 + keys.width)
    let result := snapshot.checkEdge source target (readWord request (1 + 2 * keys.width) == 1)
    return result.foldl pushWord (ByteArray.emptyWithCapacity (8 * result.size))
  | _ => throw <| IO.userError "Lasso assembly sent an unknown witness query"

private def search (invoke : Invoke) (task : Task V τ) (initial : τ)
    (keys : Keys V := .numbered .empty) : IO (Words × Keys V × τ) := do
  let (words, ids) ← config task keys
  let db ← IO.mkRef (ids, initial)
  let report ← IO.mkRef (none : Option (Snapshot V))
  let answer ← invoke words fun request => do
    match readWord request 0 with
    | 0 => IO.ofExcept (← db.modifyGet (expand task request))
    | 1 =>
      let (ids, state) ← db.get
      let (roots, snapshot) ← prepare task ids state request
      report.set (some snapshot)
      return roots
    | _ =>
      let some snapshot ← report.get
        | throw <| IO.userError "Lasso assembly requested a path before reporting a component"
      path (← db.get).1 snapshot request
  return (answer, ← db.get)

private def decode (keys : Keys V) (answer : Words) : IO (EmptinessResult V) := do
  if answer[0]? == some 0 && answer.size == 2 then return .empty answer[1]!.toNat
  let split := answer[1]?.getD 0 |>.toNat
  let width := keys.width
  let length := (answer.size - 2) / width
  if answer[0]? != some 1 || split == 0 || split + 2 > length || 2 + width * length != answer.size then
    throw <| IO.userError "Malformed Lasso assembly witness"
  let read := fun i => keys.read (answer[·]!) (2 + width * i)
  let stem ← (Array.range split).mapM read
  let loop ← (Array.range' split (length - split)).mapM read
  return .nonEmpty stem.toList loop.toList

abbrev Fair := List (List (NNF.FairDisjunct Nat))

private def pack (cs : Spec) : IO Words := do
  if cs.numOptions + cs.numOptMarks > 64 then
    throw <| IO.userError "Lasso assembly supports at most 64 option and option-mark bits combined"
  let mut words := #[]
  for i in [:cs.numOptions] do
    words := (words.push cs.optMarkMask[i]!.toUInt64).push (1 <<< i.toUInt64)
  for i in [:cs.conjunctStart.size - 1] do
    let lo := cs.conjunctStart[i]!
    let hi := cs.conjunctStart[i+1]!
    words := words.push ((((1 <<< (hi-lo)) - 1) <<< lo : Nat).toUInt64)
  return words

private def streettSnapshot (tgba : TGBA Nat) (ds : Fair) (step : LSys.StepFn Nat Nat)
    (committed selected : Nat) (inside : Vertex → Bool) : Snapshot Vertex :=
  let cs := (CompiledSpec.of (streettRSpecOfStep tgba step ds)).atBits committed
  let ambient := TGBAProduct.getSuccessorsOfStep tgba step
  let restricted := cs.spec.regionSuccs cs.restrict
  let marks := cs.spec.regionMarks cs.restrict
  let extra := (Array.range cs.numOptions).foldl (init := #[]) fun tests i =>
    if selected.testBit i then tests ++ cs.optMarks[i]! else tests
  let labels (a b : Vertex) := Id.run do
    let mut mask := marksToBitmask (marks a b)
    for test in extra, i in [:extra.size] do
      if test (a,b) then mask := mask ||| (1 <<< (cs.numMarks+i))
    return mask
  { count := cs.numMarks + extra.size, ambient
    cycle := fun a => ((restricted a).filter inside).map fun b => (b, labels a b)
    checkEdge := fun a b loop =>
      let present := (ambient a).contains b
      if !loop then #[present.toUInt64,1,0,(-1 : UInt64),0] else
        let bits := cs.edgeBits (a,b)
        #[present.toUInt64, ((restricted a).contains b).toUInt64, (marksToBitmask (marks a b)).toUInt64,
          bits.toUInt64, (bits >>> cs.numOptions).toUInt64] }

private def prune (invoke : Invoke) (sys : InternNat.IdSys Nat τ) (initial : List Nat)
    (common : Fair) (b : Fair × List (NNF Nat)) (st : InternNat.St τ) :
    IO (EmptinessResult Vertex × InternNat.St τ) := do
  let some tgba := ltl3ba ((keptProperty b.2).toNNF false)
    | throw <| IO.userError "Lasso failed to translate the temporal property"
  let ds := common ++ b.1
  let cs := CompiledSpec.of (streettRSpecOfStep tgba (fun _ : Nat => (#[], ∅)) ds)
  let task : Task Vertex (InternNat.St τ) := {
    mode := 4, count := cs.numMarks, options := cs.numOptions, groups := cs.conjunctStart.size - 1
    spec := ← pack cs
    roots := TGBAProduct.initialStates tgba initial
    expand := pruningRow sys tgba cs
    snapshot := fun state => streettSnapshot tgba ds (state.snapshot sys)
  }
  let (answer, ids, next) ← search invoke task st (.pairs rfl)
  return (← decode ids answer, next)

private def latched (mode : UInt64) (count : Nat) (roots : List V) (row : V → Row V) : Task V Unit :=
  { mode, count, roots, expand := fun _ q _ => (row q, ())
    snapshot := fun _ _ _ inside =>
      { count, ambient := fun q => (row q).1
        cycle := fun q => Id.run do
          let (targets, labels, _) := row q
          let mut edges := #[]
          for target in targets, label in labels do
            if inside target then edges := edges.push (target, marksToBitmask label)
          return edges
        checkEdge := fun _ _ _ => #[] } }

variable {σ : Type} [BEq σ] [Hashable σ]

private def cross (invoke : Invoke) (initial : List σ) (step : LSys.StepFn Nat σ)
    (tgba : TGBA Nat) (d : NNF.FairDisjunct Nat) (_ : Unit) : IO (EmptinessResult (σ × Nat) × Unit) := do
  let k := d.2.length
  let sys := latched 1 (k+1) (latchInit initial d.1.isTrue)
    (latchExpand (sysFairExpandOfStep step d.2) (sysFairExpandROfStep step d.1 d.2) k)
  let (feasible, _, _) ← search invoke sys ()
  if feasible[0]? == some 0 then return (.empty 0, ())
  unless feasible == #[1] do throw <| IO.userError "Malformed Lasso assembly feasibility result"
  let n := tgba.numAcceptSets + k
  let product := latched 2 (n+1) (latchInit (TGBAProduct.initialStates tgba initial) d.1.isTrue)
    (latchExpand (TGBAProduct.expandFairOfStep tgba step d.2)
      (TGBAProduct.keptExpandFairOfStep tgba step d.1.eval d.2) n)
  let (answer, ids, _) ← search invoke product ()
  return ((← decode ids answer).map Prod.fst, ())

private def dispatch (invoke : Invoke) (verdict total delta cursor stop : UInt64) : IO (UInt64 × UInt64) := do
  let r ← invoke #[3,verdict,total,delta,cursor,stop] fun _ =>
    throw <| IO.userError "Unexpected expansion from Lasso branch controller"
  unless r.size == 2 do throw <| IO.userError "Malformed Lasso branch response"
  if r[0]! == 3 then throw <| IO.userError "Lasso assembly exploration count overflow"
  return (r[0]!,r[1]!)

private def schedule {B α : Type} (invoke : Invoke) (bs : List B) (initial : τ)
    (run : B → τ → IO (EmptinessResult α × τ)) : IO (EmptinessResult α × τ) := do
  let stop := 3 + bs.length.toUInt64
  let mut total := 0
  let mut delta := 0
  let mut cursor := 3
  let mut state := initial
  for b in bs do
    let (code, sum) ← dispatch invoke 0 total delta cursor stop
    unless code == cursor + 1 do throw <| IO.userError "Unexpected Lasso assembly branch order"
    let (out, next) ← run b state
    match out with
    | .empty n =>
      total := sum
      delta := n.toUInt64
      cursor := code
      state := next
    | .nonEmpty .. =>
      let (last, _) ← dispatch invoke 1 sum 0 code stop
      unless last == 1 do throw <| IO.userError "Lasso assembly lost a witness"
      return (out,next)
  let (last, count) ← dispatch invoke 0 total delta cursor stop
  unless last == 0 do throw <| IO.userError "Lasso assembly left an unfinished branch"
  return (.empty count.toNat, state)

end Rows

open Rows

/-- Use the same decomposition and per-vertex expansions as
`Lasso.InternNat.checkFair` and delegate each search to the linked Lasso routines. -/
def checkFair {σ : Type} [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ]
    (invoke : Invoke) (φ : Formula Nat) (initial : List σ) (step : LSys.StepFn Nat σ)
    (edge : Nat → Bool) : IO (EmptinessResult (σ × Nat)) := do
  let split := hoistFairness (φ.toNNF false).splitConj
  let rest := rehoist split.2
  let ds := split.1 ++ rest.1
  if !InternNat.pruneApplicableNat edge φ then
    let some tgba := ltl3ba ((keptProperty rest.2).toNNF false)
      | throw <| IO.userError "Lasso failed to translate the temporal property"
    return (← schedule invoke (NNF.crossAllDNF ds) () (cross invoke initial step tgba)).1
  let mut table : IdTable σ := .empty
  let mut roots := #[]
  for q in initial do
    let (id, next) := table.intern q
    roots := roots.push id
    table := next
  let (out, final) ← schedule invoke (branches rest.2) (⟨table,0⟩ : InternNat.St (IdTable σ))
    (prune invoke (InternNat.internSys step) roots.toList ds)
  match out with
  | .empty n => return .empty n
  | .nonEmpty stem loop =>
    let some xs := stem.mapM final.table.decode?
      | throw <| IO.userError "Lasso assembly returned an unknown stem ID"
    let some ys := loop.mapM final.table.decode?
      | throw <| IO.userError "Lasso assembly returned an unknown cycle ID"
    return .nonEmpty xs ys

end Veil.LivenessMC.Assembly
