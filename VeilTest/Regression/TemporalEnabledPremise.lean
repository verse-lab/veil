module

public import Veil

/-! A premise `Enabled a` is no step of `a`. `unveil_temporal` used to take it for one: it cleared the step
`NextStep` of the module and then found no step of `a` to narrow, so nothing was known of the next state. -/

veil module TemporalEnabledPremise

individual cnt : Nat

after_init { cnt := 1 }

action up (n : Fin 2) { cnt := cnt + n.val + 1 }
action down {
  require cnt > 0
  cnt := cnt - 1
}

-- No step decreases `cnt` by more than one
temporal (only := verify) [enabledPremise] □ (⌜ cnt = 5 ⌝ ∧ Enabled down → ◯ ⌜ cnt ≥ 4 ⌝)
-- The same with a group, whose enabledness is that of its members
temporal (only := verify) [groupPremise] □ (⌜ cnt = 5 ⌝ ∧ Enabled (down ∨ up ·) → ◯ ⌜ cnt ≥ 4 ⌝)

#gen_spec

prove_temporal_by [enabledPremise]
  tclear * - hNext
  tmonotone
  unveil_temporal
  all_goals grind

prove_temporal_by [groupPremise]
  tclear * - hNext
  tmonotone
  unveil_temporal
  all_goals grind

end TemporalEnabledPremise
