module

public import Veil
public meta import Lean
meta import all Veil.Frontend.DSL.Infra.Assertions

/-! Compare the complete generated actions at all representations, including
state reads, writes and assertion sites. Both elaborations start with the same
assertion table so they allocate the same assertion-site IDs. -/

open Lean Elab Command Veil
set_option veil.deferVCGeneration true
set_option linter.unusedVariables false

elab "#compare_field_views " kind:procedureKind name:ident binders:(explicitBinders)? "{" body:doSeq "}" : command => do
  let uncached := mkIdent (name.getId.appendAfter "Uncached")
  let assertionSites := PersistentEnvExtension.getState assertionExt (← getEnv)
  for (proc, enabled) in [(uncached, false), (name, true)] do
    elabCommand (← `(section))
    try
      if !enabled then elabCommand (← `(set_option veil.action.debug.cacheFieldViews false))
      elabCommand (← `($kind:procedureKind $proc:ident $[$binders]? { $body }))
    finally
      elabCommand (← `(end))
    -- Keep the uncached definition for comparison and roll back its assertion sites.
    if !enabled then
      modifyEnv fun env => PersistentEnvExtension.setState assertionExt env assertionSites
  let cachedDo := mkIdent (name.getId ++ `do)
  let uncachedDo := mkIdent (uncached.getId ++ `do)
  elabCommand (← `(example : @$cachedDo = @$uncachedDo := rfl))

veil module FieldViewActions

param bound : Nat
individual cursor : Fin (bound + 1)
individual count : Nat
immutable individual offset : Nat
relation seen : Bool → Bool
function table (key : Bool) : Bool → Nat
veil_set_field_representation function Veil.CanonicalField
#gen_state

procedure bump {
  count := count + 1
  return count
}

#compare_field_views action scalar (step : Nat) {
  let before := count
  count := before + step
  count := count + offset
  return (before, count, cursor)
}

#compare_field_views procedure indexed (key : Bool) {
  seen key := !(seen key)
  table key false := count
  count := table key false + table key true
  return (count, seen key, seen (!key))
}

#compare_field_views procedure branches (key : Bool) {
  if h : seen key = true then
    let n ← bump
    table key true := n + count
  else
    count := count + 2
  return (count, table key true)
}

-- The matched name shadows the field in one arm. The join reopens the field.
/--
warning: local `count` shadows mutable state component `count`; references to this name resolve to the local
---
warning: local `count` shadows mutable state component `count`; references to this name resolve to the local
-/
#guard_msgs(warning) in
#compare_field_views procedure matchShadow (input : Option Nat) {
  match input with
  | some count => table true true := count
  | none => count := count + 1
  return (count, table true true)
}

#compare_field_views procedure checked {
  require count ≥ offset
  let k : Bool :| seen k = true
  count := table k true
  assert count = table k true
  return (cursor, count)
}

end FieldViewActions

veil module FieldViewResolution

individual x : Nat
#gen_state

-- The second opening must take the hit path. Disabling reuse must keep this
-- very same action definitionally equal (checked by the command above).
/-- trace: [veil.action.cacheFieldViews] verified x -/
#guard_msgs(trace) in
set_option trace.veil.action.cacheFieldViews true in
set_option veil.action.debug.verifyFieldViewCache true in
#compare_field_views procedure twoReads {
  let first := x
  return (first, x)
}

-- A qualified local wins over dot notation, even after warming a getter.
#compare_field_views procedure dottedShadow {
  let original := __veil_state.x
  x := x + 1
  let __veil_state.x := original
  return x
}

-- Switching representation parameters must also switch the logical getter.
@[instance_reducible] def readInstead {χ : State.Label → Type}
    (rep : (f : State.Label) → FieldRepresentation f.toDomain f.toCodomain (χ f))
    (n : Nat) : (f : State.Label) → FieldRepresentation f.toDomain f.toCodomain (χ f)
  | .x => { rep .x with get := fun _ => n }

#compare_field_views procedure changedRepresentation {
  let original := x
  let χ_rep := readInstead χ_rep (original + 17)
  return x
}

-- Generalized field notation accepts a method on the replacement state. The
-- getter is valid even though the cache cannot build a direct projection.
structure Alternative (χ : State.Label → Type) where
  value : χ .x

def Alternative.x (s : Alternative χ) := s.value

#compare_field_views procedure methodProjection {
  letI : MonadStateOf (Alternative χ) (VeilM __veil_mode ρ σ) :=
    { get := (fun (s : State χ) => ⟨s.x⟩) <$> get
      set := fun _ => pure ()
      modifyGet := fun f => (fun (s : State χ) => (f ⟨s.x⟩).1) <$> get }
  return x
}

end FieldViewResolution

-- These two types are kernel-equivalent. Elaborating a getter against the
-- implicit binder inserts a lambda whose body coerces the getter to Nat.
elab "fieldViewArrow" : term => do
  let implicitIndex := ((← getLCtx).findFromUserName? `implicitIndex).isSome
  let bi := if implicitIndex then BinderInfo.implicit else BinderInfo.default
  return .forallE `index (mkConst ``Nat) (mkConst ``Nat) bi

veil module FieldViewBinders

function x : fieldViewArrow
veil_set_field_representation function Veil.CanonicalField
#gen_state

instance : Coe (CanonicalField State.Label.x.toDomain State.Label.x.toCodomain) Nat :=
  ⟨fun f => f 1⟩

#compare_field_views procedure changingBinder {
  let implicitIndex := true
  return (@x 99)
}

procedure expected {
  let explicitIndex := true
  return x 1
}

example : @changingBinder.do = @expected.do := rfl

end FieldViewBinders

veil module FieldViewUniverses

individual x : Nat
#gen_state

def selectLevels.{u,v} (_ : Type (max u v)) (_ : Type u) (_ : Type v) : Nat := 7

-- The partial application leaves a universe constraint for the following
-- statement. Getter replay must preserve its postponement.
/-- trace: [veil.action.cacheFieldViews] verified x -/
#guard_msgs(trace) in
set_option trace.veil.action.cacheFieldViews true in
set_option veil.action.debug.verifyFieldViewCache true in
#compare_field_views procedure postponedUniverse {
  let f := selectLevels Type
  return x + f Nat Type
}

end FieldViewUniverses
