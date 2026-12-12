module

public import Veil

veil module TemporalProofTheoryFields

immutable individual lower : Fin 2
individual count : Nat

after_init { count := 0 }
action inc (amount : Fin 2) { count := count + amount.val }

temporal (only := verify) [advance]
  □ (⌜ count = lower.val ⌝ → (⟨ inc lower ⟩ → ◯ ⌜ count = lower.val + lower.val ⌝))
temporal (only := verify) [enabledAtLower]
  □ (⌞ 0 < lower.val ⌟ → Enabled (inc lower))

#gen_spec

-- Elaborate `lower` again inside the proof, then generalize the same theory in the premises and goal.
prove_temporal_by [advance]
  set_option veil.temporal.moduleAtoms true in
  thave h : □ (⌜ count = lower.val ⌝ → (⟨ inc lower ⟩ → ◯ ⌜ count = lower.val + lower.val ⌝)) by
    tclear * -
    tmonotone
    unveil_temporal
    grind
  tassumption

prove_temporal_by [enabledAtLower]
  set_option veil.temporal.moduleAtoms true in
  thave h : □ (⌞ 0 < lower.val ⌟ → Enabled (inc lower)) by
    tclear * -
    tmonotone
    unveil_temporal
  tassumption

end TemporalProofTheoryFields
