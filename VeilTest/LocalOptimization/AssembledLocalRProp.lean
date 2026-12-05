module

public import Veil
public meta import Lean

veil module AssembledLocality

type node
relation seen : node → Bool
function rank : node → Nat
immutable function base : node → Nat

#gen_state

ghost function chosen (n : node) : Nat :=
  if ∀ m, seen m then rank n else base n

-- The clause carries an extracted Decidable parameter through assembly.
invariant [bounded] ∀ n, chosen n ≤ rank n + base n
invariant [baseBounded] ∀ n, base n ≤ rank n + base n

after_init {
  seen N := false
  rank N := 0
}
action idle { require True }

/-- trace: [veil.localRProp.assembly] assembled locality from generated certificates -/
#guard_msgs in
set_option trace.veil.localRProp.assembly true in
#gen_spec

run_cmd do
  discard <| Lean.getConstInfo ``Invariants.core_simplified_eq

end AssembledLocality

veil module CustomAssembledLocality

individual value : Nat
after_init { value := 0 }
action idle { require True }

invariant [lower] 0 ≤ value
invariant [upper] value ≤ 10

-- An active custom instance must retain normal typeclass selection.
noncomputable abbrev customLower := @lower.instLocalRProp
attribute [local instance 2000] customLower

/-- trace: [veil.localRProp.assembly] using instance synthesis: the active locality instances are not Veil's defaults -/
#guard_msgs in
set_option trace.veil.localRProp.assembly true in
#gen_spec

run_cmd do
  discard <| Lean.getConstInfo ``Invariants.core_simplified_eq

end CustomAssembledLocality

veil module MissingAssembledLocality

individual value : Nat
after_init { value := 0 }
action idle { require True }

invariant [generated] value = 0
trusted invariant [assumed] True

-- Trusted clauses also get certificates. Disable this one explicitly to
-- exercise fallback to the generic instance for True.
attribute [-instance] assumed.instLocalRProp
/-- trace: [veil.localRProp.assembly] using instance synthesis: no active generated locality instance for MissingAssembledLocality.assumed -/
#guard_msgs in
set_option trace.veil.localRProp.assembly true in
#gen_spec

run_cmd do
  discard <| Lean.getConstInfo ``Invariants.core_simplified_eq

end MissingAssembledLocality
