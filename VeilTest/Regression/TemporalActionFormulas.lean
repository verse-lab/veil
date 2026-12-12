module

public import Veil

/-! The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` can be an action formula, such as `up ∨ down`: a group of
actions, possibly guarded, taken as one action. The proof reads it as `Lentil.action_of_pred` of the formula,
with each action `a` of the module read as `⟨ a ⟩`. A single action keeps its reading, with no
`action_of_pred`. The model checker reads only some action formulas (`TemporalCheckActionFormulas`). -/

open Lentil

veil module TemporalActionFormulas

individual bit : Bool

after_init { bit := false }

action up { bit := true }
action down { bit := false }
action hop (n : Fin 3) {
  require n.val < 2
  bit := !bit
}

-- The weak fairness of a group is that of the disjunction of its members
temporal (only := verify) [groupFair]
  𝒲ℱ (up ∨ down) → (◇ □ (Enabled up ∨ Enabled down)) → □ ◇ (⟨ up ⟩ ∨ ⟨ down ⟩)
-- A guard on the current state, and an action whose parameter is left open
temporal (only := verify) [guardedEnabled]
  Enabled (⌜ bit ⌝ ∧ (up ∨ hop ·)) → ⌜ bit ⌝ ∧ (Enabled up ∨ Enabled (hop ·))
-- An existential over the parameter of an action
temporal (only := verify) [someHop]
  𝒮ℱ (∃ n, hop n) → (□ ◇ ∃ n, Enabled (hop n)) → □ ◇ ∃ n, ⟨ hop n ⟩
-- A condition on the next state
temporal (only := verify) [nextState]
  𝒲ℱ (⟨ up ⟩ ∧ ◯ ⌜ bit ⌝) → (◇ □ Enabled (⟨ up ⟩ ∧ ◯ ⌜ bit ⌝)) → □ ◇ (⟨ up ⟩ ∧ ◯ ⌜ bit ⌝)
-- A single action, with or without parentheses, keeps its reading
temporal (only := verify) [single] 𝒲ℱ up ∧ Enabled (hop ·) ∧ 𝒮ℱ hop 1 ∧ Enabled hop ·

#gen_spec

prove_temporal_by [groupFair]
  tclear hInit hNext hInv
  tintro h
  trewrite [wf_as_implies] at h
  tsimp_action_of_pred at h
  tassumption

prove_temporal_by [guardedEnabled]
  tclear hInit hNext hInv
  tintro h
  tsimp_action_of_pred at h
  tassumption

prove_temporal_by [someHop]
  tclear hInit hNext hInv
  tintro h
  trewrite [sf_as_implies] at h
  tsimp_action_of_pred at h
  tassumption

prove_temporal_by [nextState]
  tclear hInit hNext hInv
  tintro h
  trewrite [wf_as_implies] at h
  tsimp_action_of_pred at h
  tassumption

-- A single action keeps its reading, with no `action_of_pred`
open Lean in
run_meta do
  let usesActionOfPred (n : Name) : MetaM Bool := do
    let some value := (← getConstInfo n).value? | throwError "`{n}` has no value"
    return (value.find? (·.isConstOf ``Lentil.action_of_pred)).isSome
  unless ← usesActionOfPred ``groupFair do throwError "a group is not read through `action_of_pred`"
  if ← usesActionOfPred ``single then throwError "a single action is read through `action_of_pred`"

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` may read only the current and the next state, but
  (◯◯⌜ bit ⌝)
reads 3 states
-/
#guard_msgs in
temporal (only := verify) [tooWide] 𝒲ℱ (◯ ◯ ⌜ bit ⌝)

/--
error: action `hop` takes 1 parameter(s), but 2 were given; write `·` for a parameter that can take any value
-/
#guard_msgs in
temporal (only := verify) [tooManyArguments] 𝒲ℱ (up ∨ hop · 1)

-- The model checker does not read a condition on the next state
/--
error: the model checker reads an action formula in `Enabled`, `𝒲ℱ` and `𝒮ℱ` only if it is built from the actions of this module, `∨`, `∃ x, …`, `∃ x : T, …`, and the guards `⌜ g ⌝ ∧ …` and `⌞ P ⌟ ∧ …` on the left; this formula is not. Other action formulas, such as `⟨ a ⟩ ∧ ◯ ⌜ g ⌝`, can only be proved, with `temporal (only := verify)`
-/
#guard_msgs in
temporal (only := check) [nextStateChecked] □ ◇ ⌜ bit ⌝ ∨ 𝒲ℱ (down ∨ ⟨ up ⟩ ∧ ◯ ⌜ bit ⌝)

-- Without `(only := …)`, such a property is only proved
/--
warning: `nextStateBoth` is only proved, since its model-checking definition fails to elaborate (write `temporal (only := verify)` to say so):
  the model checker reads an action formula in `Enabled`, `𝒲ℱ` and `𝒮ℱ` only if it is built from the actions of this module, `∨`, `∃ x, …`, `∃ x : T, …`, and the guards `⌜ g ⌝ ∧ …` and `⌞ P ⌟ ∧ …` on the left; this formula is not. Other action formulas, such as `⟨ a ⟩ ∧ ◯ ⌜ g ⌝`, can only be proved, with `temporal (only := verify)`
-/
#guard_msgs in
temporal [nextStateBoth] □ ◇ ⌜ bit ⌝ ∨ 𝒲ℱ (down ∨ ⟨ up ⟩ ∧ ◯ ⌜ bit ⌝)

end TemporalActionFormulas
