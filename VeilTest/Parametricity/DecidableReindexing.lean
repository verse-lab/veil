module

public import Veil

set_option veil.parametricActions true

veil module ParametricDecidableFieldRep

type node
relation ready (x : node)
veil_set_field_representation relation Veil.ArrayAsFinset

#gen_state

procedure clearReady { ready X := false }
after_init { clearReady }
-- Extracting this action used to ask for an Enumeration node after its unused instances were dropped.
action idle { require true }
action allReady { require ∀ x, ready x }

procedure checkReady { assume ∀ x, ready x; return true }
procedure relay { let ok ← checkReady; return ok }
action viaRelay { let ok ← relay; require ok }
action viaCheck { let ok ← checkReady; require ok }

invariant true
#gen_spec
#gen_executable

-- Each caller must still pass its own decision function for the concrete state.
open Lean Meta in
run_meta do
  forallTelescope (← getConstInfo ``idle.ext.extracted).type fun xs _ => do
    if ← xs.anyM fun x => return (← inferType x).isAppOf ``Veil.Enumeration then
      throwError "idle should not require an Enumeration instance"
  let checkDecision (name fieldType : Name) := do
    let usesDecision ← lambdaTelescope (← getConstInfoDefn name).value fun xs body =>
      xs.anyM fun x => do
        let .forallE _ st result _ ← inferType x | return false
        return result.isAppOf ``Decidable && st.isAppOfArity ``State 1 &&
          st.appArg!.isAppOf fieldType && body.containsFVar x.fvarId!
    unless usesDecision do throwError "{name} should use its Decidable parameter over State ({fieldType} …)"
  checkDecision ``checkReady.extracted ``FieldAbstractType
  for name in [``allReady.ext.extracted, ``checkReady.extracted.reindexed, ``relay.extracted.reindexed,
      ``viaRelay.ext.extracted, ``viaCheck.ext.extracted, ``NextAct.extracted, ``enumerableTransitionSystem, ``pickSource] do
    checkDecision name ``FieldConcreteType
  for (caller, callee) in [(``initializer.ext.extracted, ``clearReady.extracted.reindexed),
      (``checkReady.extracted, ``checkReady.extracted.reindexed),
      (``relay.extracted.reindexed, ``checkReady.extracted.reindexed),
      (``viaRelay.ext.extracted, ``relay.extracted.reindexed), (``viaCheck.ext.extracted, ``checkReady.extracted.reindexed)] do
    let body := (← getConstInfoDefn caller).value
    unless (body.find? (·.isConstOf callee)).isSome do throwError "{caller} should call {callee}"

end ParametricDecidableFieldRep
