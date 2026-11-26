module

public import Veil


open Lean Elab Tactic Meta in
elab "check_lctx_size " locals:num : tactic => do
  let lctx ← getLCtx
  -- Lean 4.32 introduces inaccessible implementation-detail locals named `__r`
  -- while elaborating generated state accessors. Veil's extensible-do port also
  -- opens a fresh implementation-detail state view before every statement.
  -- Neither is source-level and neither should affect this metric.
  let declarations := lctx.getFVarIds.filter fun id =>
    let decl := lctx.get! id
    decl.kind != .implDetail &&
      decl.userName.getRoot != `__r &&
      !Veil.isVeilImplementationDetailName decl.userName
  -- Both bodies bind the sort and its instances. The legacy body also binds
  -- seven parameters for the ambient theory, state, and field representation.
  let moduleLocals := if Veil.veil.parametricActions.get (← getOptions) then 3 else 10
  let expected := moduleLocals + locals.getNat
  unless declarations.size == expected do
    let names := declarations.map fun id => (lctx.get! id).userName
    throwError "expected {expected} local declarations, got {declarations.size}: {names}"

/-!
# Regression: per-statement state views do not leak into user scope

Every statement receives a fresh current-state view, including ordinary local
`let` statements. Those generated declarations are implementation details, so
the user-visible context below must still grow only with the source-level local
bindings.
-/

veil module PureLocalLetNoStateRefresh

type t
relation r1 : t → t → Bool
relation r2 : t → t → Bool
relation r3 : t → t → Bool

#gen_state

#guard_msgs in
action pure_local_lets {
  let z1 : Nat := (by
    check_lctx_size 0
    exact 0)
  let mut z2 : Nat := (by
    check_lctx_size 1
    exact 0)
  let z3 : Nat := (by
    check_lctx_size 2
    exact 0)
  let mut z4 : Nat := (by
    check_lctx_size 3
    exact 0)
  require z1 + z2 > z3 + z4
}

end PureLocalLetNoStateRefresh
