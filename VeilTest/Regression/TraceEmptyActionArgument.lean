module

public import Veil

-- #214. An impossible alternative must not disable idle.
veil module EmptyArgAuto
individual x : Nat
after_init { x := 0 }
action idle { x := 0 }
action unreachable (i : Fin 0) { x := i.val }
invariant [zero] x = 0
#gen_spec

/-- State 1 (via idle): -/
#guard_msgs (info, substring := true) in
sat trace [specific] { idle }

/-- State 1 (via idle): -/
#guard_msgs (info, substring := true) in
sat trace [anySat] { any action }

/--
error: Counterexample found
❌ Violation: safety_failure
  State 0 (via init):
    x = 0
  State 1 (via idle):
    x = 0
-/
#guard_msgs in
unsat trace [noAction] { any action }

-- The Lean proposition must also admit idle without a witness of Fin 0.
sat trace [idleWitness] { any action } by
  refine ⟨ActionTag_IndT, inferInstance, ActionTag_IndT.idle, ⟨⟩, ⟨0⟩, ⟨0⟩, ?_⟩
  simp [nextSimp, smtSimp]
  exact ⟨rfl, rfl⟩

#guard_msgs in
unsat trace { any 2 actions assert (x ≠ 0) }

end EmptyArgAuto

veil module TraceActionArgument

local instance : Hashable Empty := ⟨Empty.elim⟩

individual x : Bool
after_init { x := false }
action put (v : Bool) { x := v }
action unreachable (v : Bool) (_i : Empty) { x := v }
invariant True
#gen_spec

-- Check that decoding retains the chosen argument, including a non-default value.
/-- State 1 (via put(v=true)): -/
#guard_msgs (info, substring := true) in
sat trace {
  any action
  assert x
}

end TraceActionArgument
