module

public meta import Veil.Core.Tools.Verifier.Manager
public meta import Veil.Frontend.DSL.Infra.Metadata

public meta section

namespace Veil
open Lean

instance : Lean.ToJson VCStatus where
  toJson status := Lean.Json.str status.kindString

instance [ToJson ResultT] : ToJson (DischargerResult ResultT) where
  toJson res :=
    match res with
    | .proven _ data time | .disproven data time | .unknown data time => Json.mkObj [
      ("status", Json.str res.kindString),
      ("data", toJson data),
      ("time", toJson time)
    ]
    | .error exs time => Json.mkObj [
      ("status", Json.str "error"),
      ("exceptions", Json.arr (exs.map (·.2))),
      ("time", toJson time)
    ]

instance [Server.RpcEncodable ResultT] : Server.RpcEncodable (DischargerResult ResultT) where
  rpcEncode res := do
    match res with
    | .proven _ data time | .disproven data time | .unknown data time =>
      return .mkObj [("status", Json.str res.kindString), ("data", ← Server.rpcEncode data), ("time", toJson time)]
    | .error exs time => do
      return .mkObj [("status", Json.str "error"), ("exceptions", Json.arr (exs.map (·.2))), ("time", toJson time)]
  rpcDecode _ := do return default

/-- Represents the result data for a single discharger. -/
structure DischargerResultData (ResultT : Type) where
  /-- The ID of the discharger. -/
  id : DischargerId
  /-- The name of the discharger. -/
  name : Name
  /-- True iff this result comes from a theorem tagged with `@[veil]`. -/
  isInteractive : Bool := false
  /-- The status of the discharger. -/
  status : DischargeStatus ResultT
  /-- The time taken by the discharger (in milliseconds), if available. -/
  time : Option Nat
  /-- Monotonic timestamp (ms) when the discharger started, for elapsed time display. -/
  startTime : Option Nat := none
  /-- The full result of the discharger, if available. -/
  result : Option (DischargerResult ResultT)
deriving Inhabited

instance [ToJson ResultT] : ToJson (DischargerResultData ResultT) where
  toJson data :=
    let (statusStr, time, result) := match data.status with
      | .notStarted => ("notStarted", none, none)
      | .running => ("running", none, none)
      | .finished res => (res.kindString, some res.time, some res)
    Json.mkObj [
      ("id", toJson data.id),
      ("name", toJson data.name.toString),
      ("isInteractive", toJson data.isInteractive),
      ("status", Json.str statusStr),
      ("time", match time.orElse (fun _ => data.time) with | some t => toJson t | none => Json.null),
      ("startTime", match data.startTime with | some t => toJson t | none => Json.null),
      ("result", match result.orElse (fun _ => data.result) with | some r => toJson r | none => Json.null)
    ]

/-- Represents timing information for a verification condition. -/
structure TimingData (ResultT : Type) where
  /-- Total time spent on all dischargers for this VC. -/
  totalTime : Option Nat
  /-- The ID of the successful discharger, if the VC was proven. -/
  successfulDischargerId : Option DischargerId
  /-- The time taken by the successful discharger. -/
  successfulDischargerTime : Option Nat
  /-- Details of all dischargers that were run for this VC. -/
  dischargers : Array (DischargerResultData ResultT)
deriving Inhabited

instance [ToJson ResultT] : ToJson (TimingData ResultT) where
  toJson timing :=
    Json.mkObj [
      ("totalTime", match timing.totalTime with | some t => toJson t | none => Json.null),
      ("successfulDischargerId", match timing.successfulDischargerId with | some id => toJson id | none => Json.null),
      ("successfulDischargerTime", match timing.successfulDischargerTime with | some t => toJson t | none => Json.null),
      ("dischargers", Json.arr (timing.dischargers.map toJson))
    ]

/-- Represents the result of a single verification condition. -/
structure VCResult (VCMetaT ResultT : Type) where
  /-- The unique ID of the VC. -/
  id : VCId
  /-- The name of the VC. -/
  name : Name
  /-- The status of the VC: "proven", "disproven", "unknown", or "error", if determined. -/
  status : Option VCStatus
  /-- Metadata associated with this VC. -/
  metadata : VCMetaT
  /-- Timing information for this VC. -/
  timing : TimingData ResultT
  /-- If this VC is an alternative (e.g., TR-style), the ID of the primary VC it's associated with. -/
  alternativeFor : Option VCId := none
  /-- Whether this VC is currently dormant (waiting for its primary to fail). -/
  isDormant : Bool := false
  /-- True iff the selected successful witness depends on `sorryAx`, directly or transitively. -/
  proofHasSorry : Bool := false
  /-- The theorem statement text for inserting into the editor.
      Format: `theorem <name> <params> : <statement> := by sorry` -/
  theoremText : Option String := none
deriving Inhabited

instance [ToJson VCMetaT] [ToJson ResultT] : ToJson (VCResult VCMetaT ResultT) where
  toJson vcResult :=
    Json.mkObj [
      ("id", toJson vcResult.id),
      ("name", toJson vcResult.name.toString),
      ("status", match vcResult.status with | some s => toJson s | none => Json.null),
      ("metadata", toJson vcResult.metadata),
      ("timing", toJson vcResult.timing),
      ("alternativeFor", match vcResult.alternativeFor with | some id => toJson id | none => Json.null),
      ("isDormant", toJson vcResult.isDormant),
      ("proofHasSorry", toJson vcResult.proofHasSorry),
      ("theoremText", match vcResult.theoremText with | some t => toJson t | none => Json.null)
    ]

/-- Represents the complete verification results, mirroring the JSON structure
generated by the `ToJson` instance of `VCManager`. -/
structure VerificationResults (VCMetaT ResultT : Type) where
  /-- Array of all verification condition results. -/
  vcs : Array (VCResult VCMetaT ResultT)
  /-- Total number of VCs. -/
  totalVCs : Nat
  /-- Total number of dischargers that have finished executing. -/
  totalDischarged : Nat
  /-- Total number of VCs that have been successfully proven. -/
  totalSolved : Nat
  /-- Total time spent across all VCs (in milliseconds). -/
  totalTime : Nat
  /-- Current server monotonic time (ms), for computing elapsed time of running dischargers. -/
  serverTime : Nat
deriving Inhabited

deriving instance Server.RpcEncodable for DischargeStatus
deriving instance Server.RpcEncodable for DischargerResultData
deriving instance Server.RpcEncodable for TimingData
deriving instance Server.RpcEncodable for VCStatus
deriving instance Server.RpcEncodable for VCResult
deriving instance Server.RpcEncodable for VerificationResults

instance [ToJson VCMetaT] [ToJson ResultT] : ToJson (VerificationResults VCMetaT ResultT) where
  toJson results :=
    Json.mkObj [
      ("vcs", Json.arr (results.vcs.map toJson)),
      ("totalVCs", toJson results.totalVCs),
      ("totalDischarged", toJson results.totalDischarged),
      ("totalSolved", toJson results.totalSolved),
      ("totalTime", toJson results.totalTime),
      ("serverTime", toJson results.serverTime)
    ]

/-- Build `DischargerResultData` for a specific discharger of a VC. -/
def mkDischargerResultData [Monad m] [MonadError m] [MonadLiftT BaseIO m] (mgr : VCManager VCMetaT ResultT) (vc : VerificationCondition VCMetaT ResultT) (dischargerId : DischargerId) : m (DischargerResultData ResultT) := do
  let .some discharger := vc.dischargers[dischargerId]?
    | throwError s!"mkDischargerResultData: discharger {dischargerId} not found in VC {vc.uid}"
  let status := mgr.dischargerStatus vc discharger
  let result := mgr._dischargerResults[(vc.uid, dischargerId)]?
  let time := result.map (·.time)
  let startTime ← discharger.startTime
  return {
    id := dischargerId
    name := discharger.id.name
    isInteractive := discharger.isInteractive
    status := status
    time := time
    startTime := startTime
    result := result
  }

/-- Calculate total time for a VC by summing all completed dischargers; returns none if none finished -/
def VCManager.vcTotalTime (mgr : VCManager VCMetaT ResultT) (vcId : VCId) : Option Nat := do
  let vc ← mgr.nodes[vcId]?
  let times := vc.effectiveDischargers.toList.filterMap fun discharger =>
    mgr._dischargerResults[(vcId, discharger.id.dischargerId)]?.map (·.time)
  if times.isEmpty then none else some (times.foldl (· + ·) 0)

/-- Get time for successful discharger (if VC is proven) -/
def VCManager.vcSuccessfulTime (mgr : VCManager VCMetaT ResultT) (vcId : VCId) : Option Nat := Id.run do
  let .some vc := mgr.nodes[vcId]? | return none
  match vc.successful with
  | none => return none
  | some dischargerId =>
    match mgr._dischargerResults[(vcId, dischargerId)]? with
    | some res => return some res.time
    | none => return none

/-- Cache axiom checks only within one observation of a fixed Lean environment.
Different proof checkpoints can give the same declaration name different bodies. -/
structure ProofDependencyCache where
  /-- Key by the selected proof itself since a VC's witness can be replaced. -/
  witnesses : IO.Ref (ExprMap Bool)
  declarations : IO.Ref (Std.HashMap Name Bool)

def ProofDependencyCache.new : BaseIO ProofDependencyCache := do
  return { witnesses := ← IO.mkRef {}, declarations := ← IO.mkRef {} }

/-- Check the entire witness for a dependency on `sorryAx`, including arguments
inferred when Lean applied a theorem to the VC. -/
def Witness.proofHasSorry (witness : Witness) (cache? : Option ProofDependencyCache := none) :
    CoreM Bool :=
  cached (·.witnesses) witness fun _ => do
    let names := witness.getUsedConstants
    if names.contains ``sorryAx then return true
    names.anyM fun name =>
      cached (·.declarations) name fun _ => do
        return (← collectAxioms name).contains ``sorryAx
where
  -- Delay even the pure getUsedConstants traversal until a cache miss.
  cached {α : Type} [BEq α] [Hashable α] (table : ProofDependencyCache → IO.Ref (Std.HashMap α Bool))
      (key : α) (check : Unit → CoreM Bool) : CoreM Bool := do
    let some cache := cache? | check ()
    let ref := table cache
    if let some result := (← ref.get)[key]? then return result
    let result ← check ()
    ref.modify (·.insert key result)
    return result

/-- Build `TimingData` for a specific VC. -/
def mkTimingData [Monad m] [MonadError m] [MonadLiftT BaseIO m] (mgr : VCManager VCMetaT ResultT) (vc : VerificationCondition VCMetaT ResultT) : m (TimingData ResultT) := do
  let dischargerDetails ← vc.effectiveDischargers.mapM fun discharger =>
    mkDischargerResultData mgr vc discharger.id.dischargerId
  return {
    totalTime := mgr.vcTotalTime vc.uid
    successfulDischargerId := vc.successful
    successfulDischargerTime := mgr.vcSuccessfulTime vc.uid
    dischargers := dischargerDetails
  }

/-- Find the primary VC ID for an alternative VC, if this VC is an alternative. -/
def VCManager.findPrimaryVC (mgr : VCManager VCMetaT ResultT) (vcId : VCId) : Option VCId :=
  mgr.primaryOf[vcId]?

/-- Generate an interactive proof stub, or the successful discharger's theorem. -/
def mkTheoremText (vc : VerificationCondition VCMetadata ResultT) : CoreM String := do
  if vc.successful.isNone then
    if let .induction metadata := vc.metadata then
      let action ← Lean.PrettyPrinter.ppTerm (mkIdent metadata.action)
      let property ← Lean.PrettyPrinter.ppTerm (mkIdent metadata.property)
      return s!"prove_veil_invariant_goal {action.pretty} {property.pretty} using {metadata.style} by\n  sorry"
  let cmd ← vc.theoremStx
  let fmt ← Lean.PrettyPrinter.ppCommand cmd
  return s!"@[veil]\n{fmt.pretty}"

/-- Build `VCResult` for a specific VC. `includeTheoremText` controls whether
the theorem statement is pretty-printed (needed for click-to-insert stubs);
callers that render repeatedly while verification is running should pass
`false`, since pretty-printing every VC is expensive. -/
def mkVCResult [Monad m] [MonadError m] [MonadLiftT BaseIO m] [MonadLiftT CoreM m] (mgr : VCManager VCMetadata ResultT) (vcId : VCId) (includeTheoremText : Bool := true)
    (cache? : Option ProofDependencyCache := none) : m (VCResult VCMetadata ResultT) := do
  let .some vc := mgr.nodes[vcId]? | throwError s!"mkVCResult: VC {vcId} not found in manager"
  let timing ← mkTimingData mgr vc
  let proofHasSorry ← match mgr.provenWitness? vcId with
    | some (_, witness) => liftM (Witness.proofHasSorry witness cache?)
    | none => pure false
  let theoremText ← if includeTheoremText then some <$> liftM (mkTheoremText vc) else pure none
  return {
    id := vcId
    name := vc.name
    status := mgr._doneWith[vcId]?
    metadata := vc.metadata
    timing := timing
    alternativeFor := mgr.findPrimaryVC vcId
    isDormant := mgr.dormantVCs.contains vcId
    proofHasSorry := proofHasSorry
    theoremText := theoremText
  }

/-- Convert a `VCManager` to `VerificationResults` for the VCs `ids` (see
`VCManager.matchingVCs`). -/
def VCManager.toResultsOf [Monad m] [MonadError m] [MonadLiftT BaseIO m] [MonadLiftT CoreM m]
    (mgr : VCManager VCMetadata ResultT) (ids : Array VCId)
    (includeTheoremText : Bool := true) (cache? : Option ProofDependencyCache := none)
    : m (VerificationResults VCMetadata ResultT) := do
  let cache ← cache?.getDM ProofDependencyCache.new
  let vcResults ← ids.mapM fun vcId => mkVCResult mgr vcId includeTheoremText (some cache)

  let totalTime := ids.foldl (init := 0) fun acc uid =>
    acc + ((mgr.vcTotalTime uid).getD 0)

  let totalSolved := vcResults.filter (fun r => r.status == some .proven) |>.size
  let totalDischarged := vcResults.foldl (init := 0) fun acc r =>
    let finishedCount := r.timing.dischargers.filter (fun (d : DischargerResultData ResultT) =>
      match d.status with | .finished _ => true | _ => false) |>.size
    acc + finishedCount

  let serverTime ← IO.monoMsNow

  return {
    vcs := vcResults
    totalVCs := ids.size
    totalDischarged := totalDischarged
    totalSolved := totalSolved
    totalTime := totalTime
    serverTime := serverTime
  }

/-- Convert a `VCManager` to `VerificationResults`, filtering VCs by the given
predicate. -/
def VCManager.toResults [Monad m] [MonadError m] [MonadLiftT BaseIO m] [MonadLiftT CoreM m]
    (mgr : VCManager VCMetadata ResultT) (filter : VCMetadata → Bool)
    (includeTheoremText : Bool := true)
    : m (VerificationResults VCMetadata ResultT) :=
  mgr.toResultsOf (mgr.matchingVCs filter) includeTheoremText

/-- Convert a `VCManager` to `VerificationResults`, filtering to only include induction VCs.
    This is used by the `#check_invariants` widget which doesn't support trace VCs. -/
def VCManager.toVerificationResults [Monad m] [MonadError m] [MonadLiftT BaseIO m] [MonadLiftT CoreM m]
    (mgr : VCManager VCMetadata ResultT) : m (VerificationResults VCMetadata ResultT) :=
  mgr.toResults (·.isInduction)

end Veil
