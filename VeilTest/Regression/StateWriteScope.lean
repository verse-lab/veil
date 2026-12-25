module

public import Veil
meta import Veil.Frontend.DSL.Action.Elaborators

namespace StateWriteScopeTest

open Lean Parser Elab Command Term Veil
open scoped Veil.Action.DoElab

/-- This option and the reference elaborators are local to the test module. -/
meta def legacyWrites : Lean.Option Bool := ⟨`StateWriteScopeTest.legacyWrites, false⟩

/-- On the reference pass, select the previous continuation-wide opening. -/
meta def legacyReassign : Lean.Elab.Do.DoElab := fun stx dec => do
  unless legacyWrites.get (← getOptions) do throwUnsupportedSyntax
  let elem := if stx.raw.isOfKind ``Veil.Action.DoElab.stateAssignWrapper then stx.raw[1] else stx.raw
  unless elem.isOfKind ``Lean.Parser.Term.doReassign do throwUnsupportedSyntax
  Veil.Action.DoElab.elabStateReassignWithScope false ⟨elem⟩ dec

/-- The two elaborations can give private matchers and proof helpers the same name.
Remove each run's own fresh definitions before comparing the bodies in the common environment. -/
private meta def unfoldActionHelpers (initial : Environment) (body : Expr) : TermElabM Expr := do
  let current := (← getEnv).setExporting false
  let body ← withEnv initial <| Meta.unfoldDeclsFrom current body
  for name in body.getUsedConstants do
    unless initial.contains name do
      throwError "state-write equivalence cannot compare generated declaration {name}"
  return body

/-- Definitional equality can erase trace labels. Compare the arguments of choice
and assertion primitives and of calls to previously checked Veil procedures. -/
private meta def equalActionBodies (actual previous : Expr) : TermElabM Bool := do
  let used := actual.getUsedConstantsAsSet.union previous.getUsedConstantsAsSet
  let ns ← getCurrNamespace
  let procedures := (← getCurrentModule).procedures
  let calls := procedures.flatMap fun proc =>
    #[ns ++ proc.info.nameInMode .none, ns ++ proc.info.nameInMode Mode.internal,
      ns ++ proc.info.nameInMode Mode.external]
  let tracedOperations := #[``MonadNonDet.pick, ``MonadNonDet.pickSuchThat,
    ``VeilM.pickSuchThat, ``VeilM.pickSubtype, ``VeilM.require, ``VeilM.requireSubtype,
    ``VeilM.assert, ``VeilM.assertSubtype]
  let mut opaqueHeads : NameMap Name := {}
  for declName in tracedOperations ++ calls do
    if !used.contains declName then continue
    let info ← getConstInfo declName
    let name ← mkFreshUserName `_veil_scope_check_head
    -- Keep the head opaque during comparison, with the original operation
    -- as its kernel-checked body even in this temporary environment.
    Lean.addDecl <| .opaqueDecl {
      name := name
      levelParams := info.levelParams
      «type» := info.type
      value := mkConst declName (info.levelParams.map Level.param)
      isUnsafe := false }
    opaqueHeads := opaqueHeads.insert declName name
  let protect (body : Expr) := body.replace fun expr => match expr with
    | .const name levels => (opaqueHeads.find? name).map fun opaqueName => .const opaqueName levels
    | _ => none
  -- Keep traced operations opaque even when a Lean wrapper unfolds to one.
  Meta.withFreshCache <| Meta.withCanUnfoldPred (fun cfg info =>
    if tracedOperations.contains info.name then pure false else Meta.canUnfoldDefault cfg info) <|
    Meta.withNewMCtxDepth <| Meta.isDefEq (protect actual) (protect previous)

/-- Elaborate one declaration with both state-write scopes. Compare its body in
the common environment before running the normal command. -/
elab "#check_state_writes" " in " cmd:command : command => do
  let (pi, br, body) : ProcedureInfo × Option (TSyntax ``Lean.explicitBinders) × ActionSyntax ←
    match cmd with
    | `(command| after_init {$l:doSeq}) => pure (.initializer, none, l)
    | `(command| procedure $nm:ident $br:explicitBinders ? {$l:doSeq}) =>
      pure (.procedure nm.getId, br, l)
    | `(command| action $nm:ident $br:explicitBinders ? {$l:doSeq}) =>
      pure (.action nm.getId, br, l)
    | _ => throwUnsupportedSyntax
  let mod ← getCurrentModule
  let binders ← (← mod.declarationBaseParams (.procedure pi)).mapM (·.binder)
  liftTermElabMWithBinders binders fun vs => do
    let initial := (← getEnv).setExporting false
    let elaborate (legacy : Bool) := do
      let saved ← Term.saveState
      try
        Core.setMessageLog {}
        withOptions (legacyWrites.set · legacy) do
          let (params, value) ← elabProcedureBody vs pi br body
          if (← Core.getMessageLog).hasErrors then
            throwError "the {if legacy then "previous" else "current"} lowering logged an elaboration error"
          return (params.map fun p => (p.name, p.kind), ← unfoldActionHelpers initial value)
      finally
        saved.restore (restoreInfo := true)
    let (previousParams, previous) ← elaborate true
    let (params, actual) ← elaborate false
    let equal ← withEnv initial <| equalActionBodies actual previous
    unless equal && params == previousParams do
      throwError "state-write equivalence failed for {pi.name}"
  elabCommand cmd

end StateWriteScopeTest

veil module StateWriteScope

attribute [local doElem_elab Lean.Parser.Term.doReassign,
  local doElem_elab Veil.Action.DoElab.stateAssignWrapper] StateWriteScopeTest.legacyReassign

individual ready : Bool
individual count : Nat
individual index : Fin 4

#gen_state

-- A sequence of writes should see only the current field opening on each RHS.
open Lean Elab Term in
elab "read_current% " id:ident " expect_legacy " legacy:num : term <= expected => do
  let count : Nat := (← getLCtx).foldl (init := 0) fun n decl =>
    if decl.kind == .implDetail && decl.userName == id.getId then n + 1 else n
  let expectedCount := if StateWriteScopeTest.legacyWrites.get (← getOptions) then legacy.getNat else 1
  unless count == expectedCount do
    throwErrorAt id "expected {expectedCount} open views of this field, found {count}"
  elabTerm id expected

#check_state_writes in
after_init {
  ready := false
  count := if read_current% ready expect_legacy 2 then 1 else 0
  index := if (read_current% count expect_legacy 3) == 0 then 0 else 1
}

#check_state_writes in
procedure advance {
  count := count + 1
  return count
}

#check_state_writes in
procedure early (b : Bool) {
  count := count + 1
  if b then
    return count
  count := count + 2
  return count
}

#check_state_writes in
action bounded_write (n : Fin 4) {
  count := n.val
  require h : n.val < 4
  index := ⟨n.val, by exact h⟩
  count := index.val
}

#check_state_writes in
action record_hit {
  count := (← advance) + count
  ready := count == 2
  require check : ready = true
  assert check = check
  let mut n := count
  if ready then
    n := n + 1
  else
    n := 0
  count := n
}

-- A custom term elaborator can observe the local context. This test makes
-- the two lowerings deliberately produce different values and checks that the
-- verifier detects the difference.
open Lean Elab Term in
elab "ready_views%" : term => do
  let views := (← getLCtx).foldl (init := 0) fun n decl =>
    if decl.kind == .implDetail && decl.userName == `ready then n + 1 else n
  return mkNatLit views

/-- error: state-write equivalence failed for different -/
#guard_msgs in
#check_state_writes in
action different {
  ready := true
  count := ready_views%
}

-- The two runs create this helper with the same name and different bodies.
open Lean Elab Term in
elab "scope_helper%" : term => do
  let name := (← getCurrNamespace) ++ `scopeCheckHelper
  let scopedWrite := !StateWriteScopeTest.legacyWrites.get (← getOptions)
  Lean.addDecl <| .defnDecl {
    name := name
    «type» := mkConst ``Nat
    levelParams := []
    value := mkNatLit (if scopedWrite then 1 else 2)
    hints := .opaque
    «safety» := .safe }
  return mkConst name

/-- error: state-write equivalence failed for different_helper -/
#guard_msgs in
#check_state_writes in
action different_helper { count := scope_helper% }

-- A choice name is observable in the model checker's trace even though the
-- nondeterministic action denotation itself erases the name.
open Lean Elab Term in
elab "scope_pick_name%" : term => do
  let scopedWrite := !StateWriteScopeTest.legacyWrites.get (← getOptions)
  return mkStrLit (if scopedWrite then "current" else "previous")

/-- error: state-write equivalence failed for different_pick_name -/
#guard_msgs in
#check_state_writes in
action different_pick_name {
  let picked ← MonadNonDet.pick Bool (name := some scope_pick_name%)
  ready := picked
}

#check_state_writes in
procedure choose (label : String) {
  let picked ← MonadNonDet.pick Bool (name := some label)
  return picked
}

/-- error: state-write equivalence failed for different_callee_label -/
#guard_msgs in
#check_state_writes in
action different_callee_label {
  ready := false
  ready ← choose scope_pick_name%
}

def pickWrapped (label : String) : Veil.VeilM mode th σ Bool :=
  MonadNonDet.pick Bool (name := some label)

/-- error: state-write equivalence failed for different_wrapped_label -/
#guard_msgs in
#check_state_writes in
action different_wrapped_label {
  let picked ← pickWrapped scope_pick_name%
  ready := picked
}

-- Rollback must not hide errors reported by the reference elaboration.
open Lean Elab Term in
elab "previous_error%" : term => do
  if StateWriteScopeTest.legacyWrites.get (← getOptions) then
    logError "reference-only error"
  return mkNatLit 0

/-- error: the previous lowering logged an elaboration error -/
#guard_msgs in
#check_state_writes in
action previous_error { count := previous_error% }

invariant [trivial] True

#gen_spec

#check record_hit.ext.enabled_local_eq

end StateWriteScope
