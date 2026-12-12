module

public import Veil

/-! With `veil.temporal.moduleAtoms`, a formula in the body of `prove_temporal_by` can name the module's
actions, as the declaration of a temporal property does. The name of an action stands for its transition
relation at the theory `th`, and `NextStep` for that of the module. `unveil_temporal` unfolds them. -/

veil module TemporalProofActionNames

individual cnt : Nat

after_init { cnt := 1 }

action up (n : Fin 2) { cnt := cnt + n.val + 1 }
action down {
  require cnt > 0
  cnt := cnt - 1
}

temporal (only := verify) [downEnabled] □ (⌜ cnt > 0 ⌝ → Enabled down)
temporal (only := verify) [upPositive] □ (⟨ up 0 ⟩ → ◯ ⌜ cnt > 0 ⌝)
temporal (only := verify) [groupEnabled] □ (⌜ cnt > 0 ⌝ → Enabled (down ∨ up ·))

#gen_spec

-- The facts that `thave` states in the proof are the properties as declared
prove_temporal_by [downEnabled]
  set_option veil.temporal.moduleAtoms true in
  thave h : □ (⌜ cnt > 0 ⌝ → Enabled down) by
    tclear * -
    tmonotone
    unveil_temporal
    grind
  tassumption

prove_temporal_by [upPositive]
  set_option veil.temporal.moduleAtoms true in
  thave h : □ (⟨ up 0 ⟩ → ◯ ⌜ cnt > 0 ⌝) by
    tclear * -
    tmonotone
    unveil_temporal
    grind
  tassumption

-- `NextStep` is the step of `hNext`. An action formula, with a parameter left open, is read as in the
-- declaration.
prove_temporal_by [groupEnabled]
  set_option veil.temporal.moduleAtoms true in
  thave hStep : □ ⟨ NextStep ⟩ by
    tassumption
  thave hDown : □ (⌜ cnt > 0 ⌝ → Enabled down) by
    tclear * -
    tmonotone
    unveil_temporal
    grind
  thave h : □ (⌜ cnt > 0 ⌝ → Enabled (down ∨ up ·)) by
    tclear * - hDown
    tmonotone
    tintro hPos
    tsimp_action_of_pred
    tleft
    tapply hDown hPos
  tassumption

-- The transition relation of an action needs the theory `th` of `prove_temporal_by`
/--
error: `down` stands here for its transition relation at the theory `th`, as in the body of `prove_temporal_by`, but no `th` is bound here
-/
#guard_msgs in
set_option veil.temporal.moduleAtoms true in
example {σ : Type} : Lentil.pred σ := [tlfml| Enabled down]

end TemporalProofActionNames
