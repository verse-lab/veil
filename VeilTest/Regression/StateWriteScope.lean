module

public import Veil

veil module StateWriteScope

individual ready : Bool
individual count : Nat
individual index : Fin 4

#gen_state

set_option veil.action.debug.verifyStateWriteScope true

after_init {
  ready := false
  count := if ready then 1 else 0
  index := 0
}

procedure advance {
  count := count + 1
  return count
}

procedure early (b : Bool) {
  count := count + 1
  if b then
    return count
  count := count + 2
  return count
}

action bounded_write (n : Fin 4) {
  count := n.val
  require h : n.val < 4
  index := ⟨n.val, by exact h⟩
  count := index.val
}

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
action different {
  ready := true
  count := ready_views%
}

-- The two runs create this helper with the same name and different bodies.
open Lean Elab Term in
elab "scope_helper%" : term => do
  let name := (← getCurrNamespace) ++ `scopeCheckHelper
  let scopedWrite := Veil.Action.DoElab.veil.action.debug.scopeStateWrites.get (← getOptions)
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
action different_helper { count := scope_helper% }

-- A choice name is observable in the model checker's trace even though the
-- nondeterministic action denotation itself erases the name.
open Lean Elab Term in
elab "scope_pick_name%" : term => do
  let scopedWrite := Veil.Action.DoElab.veil.action.debug.scopeStateWrites.get (← getOptions)
  return mkStrLit (if scopedWrite then "current" else "previous")

/-- error: state-write equivalence failed for different_pick_name -/
#guard_msgs in
action different_pick_name {
  let picked ← MonadNonDet.pick Bool (name := some scope_pick_name%)
  ready := picked
}

procedure choose (label : String) {
  let picked ← MonadNonDet.pick Bool (name := some label)
  return picked
}

/-- error: state-write equivalence failed for different_callee_label -/
#guard_msgs in
action different_callee_label {
  ready := false
  ready ← choose scope_pick_name%
}

def pickWrapped (label : String) : Veil.VeilM mode th σ Bool :=
  MonadNonDet.pick Bool (name := some label)

/-- error: state-write equivalence failed for different_wrapped_label -/
#guard_msgs in
action different_wrapped_label {
  let picked ← pickWrapped scope_pick_name%
  ready := picked
}

-- Rollback must not hide errors reported by the reference elaboration.
open Lean Elab Term in
elab "previous_error%" : term => do
  unless Veil.Action.DoElab.veil.action.debug.scopeStateWrites.get (← getOptions) do
    logError "reference-only error"
  return mkNatLit 0

/-- error: cannot verify previous state-write lowering for previous_error: the previous lowering logged an elaboration error -/
#guard_msgs in
action previous_error { count := previous_error% }

invariant [trivial] True

#gen_spec

#check record_hit.ext.enabled_local_eq

end StateWriteScope
