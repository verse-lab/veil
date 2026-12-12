module

meta import Veil.Core.Tools.Verifier.Server

public meta section

open Lean Elab Term Meta

syntax (name := _root_.veil) "veil" : attr

namespace Veil.Verifier

private def veilAttrName : Name :=
  Name.mkSimple "veil"

private def vcNameMatches (vcName declName : Name) : Bool :=
  vcName == declName || vcName == Name.mkSimple declName.getString!

private def findMatchingVCs (mgr : VCManager VCMetadata SmtResult)
    (declName : Name) : Array VCId :=
  mgr.nodes.toArray.filterMap fun (vcId, vc) =>
    if vcNameMatches vc.name declName then some vcId else none

private def interactiveDischargerName (theoremName : Name) : Name :=
  Name.mkSimple s!"{theoremName.getString!}_INTERACTIVE"

private def validateTheoremWitness (declName : Name) (vcStatement : VCStatement) :
    CoreM (Except Exception Expr) := do
  try
    let witness ← MetaM.run' do
      let expectedType ← TermElabM.run' do
        vcStatement.type
      -- `@name` first: its declared type is compared with the VC's as it stands. The bare name makes
      -- the app elaborator look for further implicit arguments by `whnf` of the theorem's type, which
      -- for an initializer theorem unfolds the reducible specification into the whole initializer.
      -- The bare name is kept for a statement whose binders differ from the VC's (e.g. reordered).
      let elaborate (stx : Term) : TermElabM Expr :=
        withSynthesize (postpone := .no) $ withoutErrToSorry $ elabTermEnsuringType stx expectedType
      let witness ← instantiateMVars <| ← TermElabM.run' do
        let saved ← saveState
        try elaborate (← `(@$(mkIdent declName)))
        catch _ =>
          saved.restore
          elaborate (mkIdent declName)
      if witness.hasMVar || witness.hasFVar || witness.hasSyntheticSorry then
        throwError "unsolved goals"
      pure witness
    pure (.ok witness)
  catch ex =>
    pure (.error ex)

private def mkFinishedTheoremDischarger (managerId : ManagerId)
    (vc : VerificationCondition VCMetadata SmtResult) (theoremName : Name)
    (result : Task (DischargerResult SmtResult)) : BaseIO (Discharger SmtResult) := do
  let id : DischargerIdentifier := {
    vcId := vc.uid
    -- Projection assigns the final position in the checkpoint's array.
    dischargerId := vc.dischargers.size
    name := interactiveDischargerName theoremName
    managerId := managerId
  }
  let cancelTk ← IO.CancelToken.new
  let task : SnapshotTreeTask := .pure default
  let startTimePromise ← IO.Promise.new
  startTimePromise.resolve (← IO.monoMsNow)
  let resultPromise ← IO.Promise.new
  discard <| BaseIO.mapTask resultPromise.resolve result
  return {
    id := id
    isInteractive := true
    term := mkIdent theoremName
    cancelTk := cancelTk
    task := some task
    startTimePromise := startTimePromise
    resultPromise := resultPromise
    mkTask := pure task
  }

private def registerFinishedTheoremDischarger
    (owner : VCManagerEnvironment) (managerId : ManagerId)
    (declName : Name) (result : Task (DischargerResult SmtResult)) : AttrM (Except String Unit) := do
  -- Recheck the captured owner generation after validation, and commit the
  -- immutable registration while holding its lock. A reset cannot interleave.
  owner.manager.atomically fun ref => do
    let mgr ← ref.get
    if mgr._managerId != managerId then
      return Except.error "verification manager was reset during theorem validation"
    let registrations := (interactiveRegistrationsExt.getState (← getEnv))[managerId]?.getD #[]
    let vcIds := findMatchingVCs mgr declName
    if vcIds.isEmpty then
      return Except.error s!"`@[veil]` could not find a verification condition named `{declName}`"
    else if vcIds.size = 1 then
      let vcId := vcIds[0]!
      let some vc := mgr.nodes[vcId]?
        | return Except.error s!"`@[veil]` found verification condition {vcId}, but it is no longer registered"
      let discharger ← mkFinishedTheoremDischarger managerId vc declName result
      let registrations := match registrations.findIdx? (fun (d, _) =>
          d.id.vcId == discharger.id.vcId && d.id.name == discharger.id.name) with
        | some i => registrations.set! i (discharger, result)
        | none => registrations.push (discharger, result)
      modifyEnv fun env => interactiveRegistrationsExt.modifyState env (·.insert managerId registrations)
      return Except.ok ()
    else
      return Except.error s!"`@[veil]` is ambiguous for `{declName}`; matched {vcIds.size} verification conditions"

private def registerTheoremDischarger (declName : Name)
    (sorryResult : Task (Option (DischargerResult SmtResult))) : AttrM Unit := do
  let res ← do
    let owner ← getVCManagerOwner
    let mgr ← owner.manager.atomically fun ref => ref.get
    let vcIds := findMatchingVCs mgr declName
    if vcIds.isEmpty then
      pure <| Except.error s!"`@[veil]` could not find a verification condition named `{declName}`"
    else if vcIds.size = 1 then
      let vcId := vcIds[0]!
      let some vc := mgr.nodes[vcId]?
        | pure <| Except.error s!"`@[veil]` found verification condition {vcId}, but it is no longer registered"
      let witnessResult ← validateTheoremWitness declName vc.toVCStatement
      match witnessResult with
      | .error ex => do
        let message ← ex.toMessageData.toString
        let result : DischargerResult SmtResult :=
          .error #[(ex, Json.str message)] 0
        registerFinishedTheoremDischarger owner mgr._managerId declName (.pure result)
      | .ok witness => do
        -- Proven, unless the proof turns out to have `sorry`.
        let result := sorryResult.map (sync := true) fun found =>
          found.getD (.proven (some witness) none 0)
        registerFinishedTheoremDischarger owner mgr._managerId declName result
    else
      pure <| Except.error s!"`@[veil]` is ambiguous for `{declName}`; matched {vcIds.size} verification conditions"
  if let .error err := res then throwError err

/-- User-facing message for theorems containing `sorry`: either synthetic or explicit -/
private def theoremSorryMessage (declName : Name) (value : Expr) : String :=
  if value.hasSyntheticSorry then
    s!"interactive proof `{declName}` does not discharge the goal (it has a synthetic `sorry`)"
  else
    s!"interactive proof `{declName}` contains `sorry`"

/-- The result of a theorem whose proof has `sorry`, once the proof is elaborated: none when it
has none. -/
private def sorryResult (declName : Name) (info : ConstantInfo) : Option (DischargerResult SmtResult) :=
  match info with
  | .thmInfo thm =>
    if thm.value.hasSorry then
      let text := theoremSorryMessage declName thm.value
      some (.error #[(Exception.error Syntax.missing (MessageData.ofFormat text), Json.str text)] 0)
    else none
  | _ => none

initialize
  registerBuiltinAttribute {
    name := veilAttrName
    descr := "register a theorem as an exact discharger for the verification condition with the same name"
    add := fun declName stx kind => do
      unless kind == AttributeKind.global do
        throwAttrMustBeGlobal veilAttrName kind
      -- Public theorems are exported as axioms; inspect the local proof to
      -- retain the checks for unfinished interactive proofs. Under `Elab.async`
      -- the proof may still be elaborating: only its statement is read here
      -- (the witness is checked against the goal by its type), and whether it
      -- has `sorry` is the registered result's to wait for, so that the
      -- command thread never waits for a proof.
      let info ← withoutExporting <| getAsyncConstInfo declName
      unless info.kind == .thm do
        throwError "`[veil]` only applies to theorems"
      registerTheoremDischarger declName (info.constInfo.map (sync := true) (sorryResult declName))
  }

end Veil.Verifier
