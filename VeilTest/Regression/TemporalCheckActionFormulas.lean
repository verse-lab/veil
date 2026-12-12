module

public import Veil

/-! The model checker reads an action formula in `Enabled`, `𝒲ℱ` and `𝒮ℱ` if it is built from actions, `∨`,
`∃` and guards on the left. `Enabled` and `⟨ … ⟩` distribute over these, as they do in the proof. -/

open Lentil

veil module TemporalCheckActionFormulas

abbrev Loc := Fin 3
individual loc : Loc

after_init { loc := (0 : Loc) }

-- `hop src dst` moves from `src` to another location `dst`
action hop (src dst : Loc) {
  require loc = src ∧ src ≠ dst
  loc := dst
}
-- Never enabled
action halt {
  require False
}

-- HOLDS: `Enabled` distributes over `∨`, `∃` and a guard on the left
temporal (only := check) [enabledOr] □ (Enabled (hop · 1 ∨ halt) ↔ Enabled (hop · 1) ∨ Enabled halt)
temporal (only := check) [enabledExists] □ (Enabled (∃ s, hop s 1) ↔ Enabled (hop · 1))
temporal (only := check) [enabledGuard] □ (Enabled (⌜ loc = 0 ⌝ ∧ hop · 1) ↔ ⌜ loc = 0 ⌝ ∧ Enabled (hop 0 1))
-- HOLDS: the never enabled `halt` adds nothing to the group, which is as fair as `hop · 1`
temporal (only := check) [groupIntoOne] 𝒲ℱ (hop · 1 ∨ halt) → □ ◇ ⌜ loc = 1 ⌝
-- FAILS: the run `0, 2, 0, 2, …` takes a step of the group at every step
temporal (only := check) [groupOutOfZeroOrTwo] 𝒲ℱ (hop 0 ∨ hop 2) → □ ◇ ⌜ loc = 1 ⌝

#gen_spec

-- HOLDS. Declared after `#gen_spec`, both definitions are generated here, and neither fails with a warning.
#guard_msgs in
temporal [guardedGroup] 𝒮ℱ (⌜ loc ≠ 1 ⌝ ∧ ∃ s : Loc, hop s 1) → □ ◇ ⌜ loc = 1 ⌝

/-- info: ✅ No liveness violation (checked 5 properties, explored 23 product states) -/
#guard_msgs in
#temporal_check [enabledOr] [enabledExists] [enabledGuard] [groupIntoOne] [guardedGroup] interpreted {}
/-- error: ❌ Violation: liveness_failure (violates: groupOutOfZeroOrTwo) -/
#guard_msgs (substring := true) in
#temporal_check [groupOutOfZeroOrTwo] interpreted {}

end TemporalCheckActionFormulas
