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

/--
info: ✅ Satisfying trace found
  State 0 (via init):
    x = 0
  State 1 (via idle):
    x = 0
-/
#guard_msgs in
sat trace [specific] { idle }

/--
info: ✅ Satisfying trace found
  State 0 (via init):
    x = 0
  State 1 (via idle):
    x = 0
-/
#guard_msgs in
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
unsat trace {
  any 2 actions
  assert (x ≠ 0)
}

end EmptyArgAuto

veil module TraceActionArgument

local instance : Hashable Empty := ⟨Empty.elim⟩

individual x : Bool
after_init { x := false }
action put (v : Bool) { x := v }
action unreachable (v : Bool) (_i : Empty) { x := v }
invariant True
#gen_spec

-- Empty can occur after an inhabited parameter. The chosen action's argument
-- must still be visible to the model decoder.
/--
info: ✅ Satisfying trace found
  State 0 (via init):
    x = false
  State 1 (via put(v=true)):
    x = true
-/
#guard_msgs in
sat trace {
  any action
  assert x
}

end TraceActionArgument
