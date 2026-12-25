module

public import Examples.TLA.Paxos
meta import all Veil.Frontend.DSL.Module.Elaborators.Core
meta import Veil.Frontend.DSL.Module.Util.ForModelChecker
import Decode

/-!
Run sequential or parallel Lace on the original Paxos model. The sequential
mode can also dump the ordered outcomes on a BFS prefix for comparison.
-/

open Veil Paxos Veil.ModelChecker Veil.ModelChecker.Concrete
namespace PaxosOracle

abbrev A := Fin 3
abbrev V := Fin 3
abbrev M (n : Nat) := PaxosMsg A V n
abbrev Q := MinQuorum A
abbrev S := PaxosCertificate.S
abbrev K (n : Nat) := Label A V Q n (OrdList (M n)) (OrdList A)
abbrev R (n : Nat) := Theory A V Q n (OrdList (M n)) (OrdList A)

variable {n : Nat}

def lane (x b : Nat) : Nat := x >>> (15 * (b - 1)) &&& 0x7fff

def proposal (x b : Nat) : Nat :=
  if b == 0 then 0 else (lane x b >>> 10) &&& 3

def valueCode (v : Option V) : Nat := v.elim 0 (·.val + 1)

/-- Reconstruct the highest ballot promised or voted for and the last vote
of an acceptor, considering only ballots strictly below the given bound. -/
def history (x : Nat) (a : A) (bound : Nat) : Nat × Nat := Id.run do
  let mut highest := 0
  let mut voted := 0
  for b in [1:bound] do
    let row := lane x b
    if row.testBit (12 + a.val) then
      voted := b
      highest := b
    if (row >>> (1 + 3 * a.val)) &&& 7 != 0 then highest := b
  return (highest, voted)

/-- Encode the messages and check every field omitted from the native key. -/
def encode (s : S n) : Except String Nat := do
  if n > 3 then throw "too many ballots"
  let msgs := (s.msgs : OrdList (M n)).val
  let mut x := 0
  for m in msgs do
    let b := m.ballot.val
    if b == 0 then throw "message on the sentinel ballot"
    let (shift, mask, payload) := match m with
      | .phase1a _ => (0, 1, 1)
      | .phase1b a _ vb _ => (1 + 3 * a.val, 7, vb.val + 1)
      | .phase2a _ v => (10, 3, v.val + 1)
      | .phase2b a _ _ => (12 + a.val, 1, 1)
    if lane x b &&& (mask <<< shift) != 0 then throw "conflicting messages"
    x := x ||| (payload <<< (15 * (b - 1) + shift))
  for m in msgs do
    match m with
    | .phase1b a b vb v =>
      if vb.val != (history x a b.val).2 || valueCode v != proposal x vb.val then
        throw "inconsistent phase 1b response"
    | .phase2b _ b v =>
      if v.val + 1 != proposal x b.val then throw "inconsistent phase 2b vote"
    | _ => pure ()
  for a in [0:3] do
    let a : A := Fin.ofNat 3 a
    let (highest, voted) := history x a (n + 2)
    let mb := (s.maxBal : Std.ExtTreeMap A (BallotTy n)).get? a
    let vb := (s.maxVBal : Std.ExtTreeMap A (BallotTy n)).get? a
    let val := (s.maxVal : Std.ExtTreeMap A (Option V)).get? a
    if mb.map Fin.val != some highest || vb.map Fin.val != some voted ||
        val.map valueCode != some (proposal x voted) then
      throw s!"acceptor {a} fields disagree with messages for key {x}"
  return x

def label : K n → Nat
  | .Phase1a b => b.val
  | .Phase1b a => 10 + a.val
  | .Phase2a b => 20 + b.val
  | .Phase2b a => 30 + a.val

def put64 (buf : ByteArray) (x : Nat) : ByteArray :=
  Nat.fold 8 (init := buf) fun i _ acc => acc.push (x >>> (8 * i)).toUInt8

-- Three words per state, then two per successful transition, all little-endian.
def row (params : SearchParameters (R n) (S n)) (th : R n)
    (s : S n) (ts : Transitions (K n) Int (S n)) : IO ByteArray := do
  unless ts.failures.isEmpty do throw <| IO.userError "unexpected assertion failure"
  let mut failed := 0
  for name in violatedInvariantNames params th s do
    match name.getString! with
    | "Consistency" => failed := failed ||| 1
    | "TypeOK" => failed := failed ||| 2
    | _ => throw <| IO.userError s!"unexpected violated invariant: {name}"
  let x ← IO.ofExcept (encode s)
  let mut buf := put64 (put64 (put64 .empty x) failed) ts.successes.length
  for (l, t) in ts.successes do
    let y ← IO.ofExcept (encode t)
    buf := put64 (put64 buf (label l)) y
  return buf

abbrev Sys (n : Nat) (th : R n) :=
  EnumerableTransitionSystem (R n) (List (R n)) (S n) (List (S n)) Int (K n)
    (Transitions (K n) Int (S n)) th

/-- Check any nonempty run of complete rows independently, without replaying
earlier BFS steps. Coverage and BFS order across rows are separate checks. -/
def verifyRows {th : R n} (sys : Sys n th) (params : SearchParameters (R n) (S n))
    (file : IO.FS.Handle) : IO Unit := do
  unless (params.violatedAssumptions th).isEmpty do throw <| IO.userError "failed assumption"
  let sys := restrictSystemByStateConstraints sys params th
  let [initial] := sys.initStates | throw <| IO.userError "expected exactly one initial state"
  unless (← IO.ofExcept (encode initial)) == 0 do
    throw <| IO.userError "expected the initial Paxos state to encode as zero"
  let mut states := 0
  let mut edges := 0
  repeat
    let head ← file.read 8
    if head.isEmpty then break
    unless head.size == 8 do throw <| IO.userError s!"partial state key at row {states}"
    let x := head.toUInt64LE!.toNat
    let some s := PaxosCertificate.decode n x
      | throw <| IO.userError s!"illegal key {x} at row {states}"
    unless params.satisfiesConstraints th s do
      throw <| IO.userError s!"state constraint violated by key {x} at row {states}"
    -- Read exactly as many bytes as Veil expects, regardless of the count
    -- supplied by the file. Compare the re-encoded pre-state as well.
    let expected ← row params th s (sys.tr th s)
    let actual := head ++ (← file.read (expected.size - 8).toUSize)
    if actual != expected then
      let word := fun (bytes : ByteArray) (i : Nat) =>
        (bytes.extract (8*i) (8*i+8)).toUInt64LE!.toNat
      for i in [:actual.size / 8] do
        if word actual i != word expected i then
          let field := match i with
            | 0 => "pre-state"
            | 1 => "safety flags"
            | 2 => "edge count"
            | _ => s!"edge {(i-3)/2} {if i % 2 == 1 then "label" else "successor"}"
          throw <| IO.userError s!"row {states}, state {x}, {field}: got {word actual i}, expected {word expected i}"
      throw <| IO.userError s!"truncated row {states}, state {x}: got {actual.size} of {expected.size} bytes"
    states := states + 1
    edges := edges + (expected.size - 24) / 16
  if states == 0 then throw <| IO.userError "empty row file"
  IO.println <| (Lean.Json.mkObj [("states", Lean.toJson states), ("edges", Lean.toJson edges)]).compress

structure Stats where
  verdict : Nat
  visited : Nat
  steps : Nat
  edges : Nat
deriving BEq, Inhabited

/-- Bounded version of the stock sequential loop. No progress calls or trace
recovery. Dequeuing an empty queue for the final time is one step. -/
@[noinline] def run {th : R n} (sys : Sys n th) (params : SearchParameters (R n) (S n))
    (fuel : Nat) (out : Option IO.FS.Handle) : IO Stats := do
  unless (params.violatedAssumptions th).isEmpty do return ⟨3, 0, 0, 0⟩
  let sys := restrictSystemByStateConstraints sys params th
  let mut ctx := SequentialSearchContext.initial (σₕ := Nat) (T := LabelVector (K n)) sys
  let mut steps := 0
  for _ in [:fuel] do
    if ctx.base.hasFinished then break
    if let some file := out then
      if let some (item, _) := ctx.queue.dequeue? then
        let ts := sys.tr th item.state
        file.write (← row params th item.state ts)
        ctx := ctx.bfsStep params th (fun _ _ => ts)
      else
        ctx := ctx.bfsStep params th sys.tr
    else
      ctx := ctx.bfsStep params th sys.tr
    steps := steps + 1
  let verdict := match ctx.base.finished with
    | none => 0
    | some .exploredAllReachableStates => 1
    | some (.earlyTermination (.reachedDepthBound _)) => 2
    | some (.earlyTermination (.foundViolatingState ..)) => 4
    | some (.earlyTermination (.deadlockOccurred ..)) => 5
    | some (.earlyTermination (.assertionFailed ..)) => 6
    | some (.earlyTermination .cancelled) => 7
  return ⟨verdict, ctx.log.size, steps, ctx.base.statesFound - sys.initStates.length⟩

/-- Run the production MapReduce checker once with the sharded HAMT. The
final progress record gives aggregate counts independent of worker order. -/
def parallel {th : R n} (sys : Sys n th) (params : SearchParameters (R n) (S n))
    (picks : Unit → PickSource (S n) (K n)) (workers : Nat) : IO Unit := do
  let (id, cancel) ← allocProgressInstance (.modelCheck {})
  let config : ParallelConfig := { numSubTasks := workers }
  let start ← IO.monoNanosNow
  let result ← findReachable (σₕ := Nat) (ShardOf := HAMTMapShard Nat)
    sys picks params (some config) id cancel
  let stop ← IO.monoNanosNow
  let .modelCheck stats := (← getProgress id).details
    | throw <| IO.userError "missing model checker statistics"
  let verdict := match result with
    | .noViolationFound _ .exploredAllReachableStates => 1
    | .noViolationFound _ (.earlyTermination _) => 2
    | .foundViolation _ (.assumptionFailure _) _ _ => 3
    | .foundViolation _ (.safetyFailure _) _ _ => 4
    | .foundViolation _ .deadlock _ _ => 5
    | .foundViolation _ (.assertionFailure _) _ _ => 6
    | .cancelled => 7
  let edges := stats.actionStats.foldl (fun acc a => acc + a.statesGenerated) 0
  if let .noViolationFound count .exploredAllReachableStates := result then
    let initial := (restrictSystemByStateConstraints sys params th).initStates.length
    unless count == stats.distinctStates && stats.queue == 0 && edges + initial == stats.statesFound do
      throw <| IO.userError "inconsistent final parallel search counters"
  IO.println <| (Lean.Json.mkObj [
    ("workers", Lean.toJson workers), ("verdict", Lean.toJson verdict),
    ("visited", Lean.toJson stats.distinctStates), ("edges", Lean.toJson edges),
    ("diameter", Lean.toJson stats.diameter), ("ns", Lean.toJson (stop - start))]).compress

def driver (n : Nat) {th : R n} (sys : Sys n th) (params : SearchParameters (R n) (S n))
    (picks : Unit → PickSource (S n) (K n))
    (args : List String) : IO Unit := do
  let names := params.invariants.map (·.name.getString!)
  unless names.length == 2 && names.contains "Consistency" && names.contains "TypeOK" do
    throw <| IO.userError s!"unexpected Paxos invariant list: {names}"
  if let ["--verify-rows", path] := args then
    return ← IO.FS.withFile path .read (verifyRows sys params)
  let usage := IO.userError "usage: --fuel N [--reps N | --rows PATH] or --verify-rows PATH or --parallel N"
  if let ["--parallel", s] := args then
    let some (k+1) := s.toNat? | throw usage
    return ← parallel sys params picks (k+1)
  let "--fuel" :: count :: rest := args | throw usage
  let some fuel := count.toNat? | throw usage
  let (reps, out) ← match rest with
    | [] => pure (1, none)
    | ["--reps", s] =>
      let some (r+1) := s.toNat? | throw usage
      pure (r+1, none)
    | ["--rows", path] => do pure (1, some (← IO.FS.Handle.mk path .write))
    | _ => throw usage
  -- An explicit repetition count requests a benchmark. Warm up once with
  -- exactly the same fuel, leaving encoding and file output out of timings.
  let warmup := rest.head? == some "--reps"
  let mut last ← if warmup then run sys params fuel none else pure default
  let start ← IO.monoNanosNow
  for i in [:reps] do
    let st ← run sys params fuel out
    if (warmup || i != 0) && last != st then throw <| IO.userError "inconsistent sequential search"
    last := st
  let stop ← IO.monoNanosNow
  if let some file := out then file.flush
  IO.println <| (Lean.Json.mkObj [
    ("verdict", Lean.toJson last.verdict), ("visited", Lean.toJson last.visited),
    ("steps", Lean.toJson last.steps), ("edges", Lean.toJson last.edges),
    ("ns", Lean.toJson (stop - start))]).compress

end PaxosOracle

-- Use the same elaborator as #model_check to obtain the executable system,
-- assumptions, invariants, termination conditions and action dispatcher.
open Lean Elab Command in
run_cmd do
  let some em ← getExecutableModule? `Paxos | throwError "expected executable Paxos"
  let some n := (← IO.getEnv "PAXOS_MAX_BALLOT").getD "3" |>.toNat?
    | throwError "expected PAXOS_MAX_BALLOT from 0 to 3"
  unless n ≤ 3 do throwError "expected PAXOS_MAX_BALLOT from 0 to 3"
  withOpenNamespaces [`Veil, em.name] do
    let spec ← `(__veil_instantiation_of% $(mkIdent em.name) {
      value := Fin 3, acceptor := Fin 3, quorum := MinQuorum (Fin 3),
      maxBallot := $(quote n), MsgSet := OrdList _, AcceptorSet := OrdList _ })
    let call ← mkExecutionCall em {} spec (← `({})) fun ctx => do
      let picks ← mkPickSourceTerm em ctx.instSortArgs ctx.theoryArg
      `(PaxosOracle.driver $(quote n) $(ctx.sysWithoutLog) $(ctx.searchParams) (fun _ => $picks))
    elabCommand (← `(command| public def $(mkIdent `main) : List String → IO Unit := $call))

run_meta do
  if let some path ← IO.getEnv "PAXOS_IMPORTS" then
    let imports ← Veil.ModelChecker.Compilation.executionImports (← Lean.getEnv)
    IO.FS.writeFile path (Lean.toJson imports).compress
