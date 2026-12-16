module

public import Veil

/-! `unveil_temporal` splits a conjunction in the finite window, such as `◯ ⌜ x ∧ y ⌝`, into
one goal per conjunct, and unveils every one of them, not only the first.
`veil_solve_temporal` solves every one of them. The goals that exist before either tactic runs
are left as they are. -/

veil module TemporalUnveilBranches

individual x : Bool
individual y : Bool

after_init { x := false; y := false }

action up { x := true; y := true }

temporal (only := verify) [bothSet] □ ◯ ⌜ x ∧ y ⌝
temporal (only := verify) [bothSetDesugared] □ ◯ ⌜ x ∧ y ⌝
temporal (only := verify) [twoGoals] (□ ◯ ⌜ x ∧ y ⌝) ∧ (□ ◯ ⌜ y ⌝)

#gen_spec

-- Both goals see the update of `up`. The second used to keep `NextStep` abstract.
prove_temporal_by [bothSet]
  tclear * - hNext
  tmonotone
  unveil_temporal
  all_goals grind

-- `unveil_temporal` works on the main goal: its goals come first, and the second
-- temporal goal is still there afterwards, unchanged.
prove_temporal_by [twoGoals]
  tclear * - hNext
  tsplit_ands
  all_goals tmonotone
  unveil_temporal
  · grind
  · grind
  unveil_temporal
  grind

-- The desugaring runs the steps on each goal under `on_goal`, at the goal's position.
/--
on_goal 2 =>
-/
#guard_msgs (substring := true) in
prove_temporal_by [bothSetDesugared]
  tclear * - hNext
  tmonotone
  set_option veil.desugarTactic true in
  unveil_temporal
  all_goals grind

end TemporalUnveilBranches

set_option veil.smt.trust false

veil module TemporalSolveBranches

type node
relation a : node → Bool
relation b : node → Bool

after_init { a N := false; b N := false }

action up (n : node) { a n := true; b n := true }

temporal (only := verify) [bothSet] ∀ n : node, □ (⟨ up n ⟩ → ◯ ⌜ a n ∧ b n ⌝)
temporal (only := verify) [twoGoals]
  (∀ n : node, □ (⟨ up n ⟩ → ◯ ⌜ a n ∧ b n ⌝)) ∧ (∀ n : node, □ (⟨ up n ⟩ → ◯ ⌜ b n ⌝))

#gen_spec

-- `veil_solve_temporal` solves both goals that unveiling leaves.
prove_temporal_by [bothSet]
  tintro n
  tclear * -
  tmonotone
  veil_solve_temporal

-- Each call works on the main goal and leaves the second temporal goal to the next call.
prove_temporal_by [twoGoals]
  tclear * -
  tsplit_ands
  all_goals (tintro n; tmonotone)
  veil_solve_temporal
  veil_solve_temporal

end TemporalSolveBranches
