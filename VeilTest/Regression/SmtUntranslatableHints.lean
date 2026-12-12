module

public import Veil

set_option veil.smt.trust true

/-
`veil_smt` passes every proposition in the context to lean-smt. With a `TSet`
instance, `veil_fol` splits it into its laws (`toList_contains_iff`,
`subsets_iff`, `insert_idempotent`, ...), which mention `List`; lean-smt cannot
translate them (`incorrect number of universe levels List`), and before
`veil_smt` left such hints out, every goal below failed with that error,
although none of them needs the set.
-/

veil module SmtUntranslatableHints

type node
type nodeSet
instantiate nset : TSet node nodeSet

relation leader : node -> Bool
individual members : nodeSet

#gen_state

after_init {
  leader N := false
  members := TSet.empty
}

action elect (n : node) {
  require ∀ m, ¬ leader m
  leader n := true
  members := TSet.insert n members
}

invariant [one_leader] leader N ∧ leader M → N = M

#gen_spec

/--
info: Initialization must establish the invariant:
  doesNotThrow ... ✅
  one_leader ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  elect
    doesNotThrow ... ✅
    one_leader ... ✅
---
warning: Trusting SMT solver for 2 goals. `set_option veil.smt.trust false` to enable proof reconstruction.
-/
#guard_msgs in
#check_invariants

end SmtUntranslatableHints

/-
When hints were left out, a `sat` answer is a model of the remaining premises
only, not a counterexample: the goal is reported undecided (`HINTS_DROPPED`),
never disproven. Here the invariant is false, and the `TSet` laws are dropped.
-/

veil module SmtUntranslatableHintsSat

type node
type nodeSet
instantiate nset : TSet node nodeSet

relation leader : node -> Bool
individual members : nodeSet

#gen_state

after_init {
  leader N := false
  members := TSet.empty
}

action elect (n : node) {
  leader n := true
  members := TSet.insert n members
}

invariant [no_leader] ¬ leader N

#gen_spec

/--
error: 1 verification condition could not be discharged automatically
Initialization must establish the invariant:
  doesNotThrow ... ✅
  no_leader ... ✅
The following set of actions must preserve the invariant and successfully terminate:
  elect
    doesNotThrow ... ✅
    no_leader ... ❓
      Reasons for Unknown:
        elect_no_leader_0_WP, elect_no_leader_tr_0_TR
          HINTS_DROPPED: 3 (nset.insert_idempotent, nset.toList_contains_iff, nset.subsets_iff): a model of the remaining premises, not a counterexample
---
warning: Trusting SMT solver for 1 goal. `set_option veil.smt.trust false` to enable proof reconstruction.
---
info: Insert theorem stubs for undischarged verification conditions:

  [apply] prove_veil_invariant_goal elect no_leader using wp by
    sorry
-/
#guard_msgs in
#check_invariants

end SmtUntranslatableHintsSat
