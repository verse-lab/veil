module

public import Veil

/-! `unveil_temporal` unfolds an action formula, such as the group `leftClear ∨ rightClear` of
`𝒲ℱ (leftClear ∨ rightClear)`. The enabledness of a group becomes that of its members, and a step of a group
becomes one goal per member, each of which is narrowed to that member's transition. -/

open Lentil

veil module TemporalUnveilGroups

individual pending : Bool
individual flag : Bool

after_init {
  pending := true
  flag := true
}

action leftClear {
  require pending ∧ flag
  pending := false
}
action rightClear {
  require pending ∧ ¬flag
  pending := false
}
action switchBranch { flag := !flag }

-- Weak fairness of the group is enough, while that of each member alone is not (the run that keeps
-- switching enables each member only every other step)
temporal (only := verify) [progress] 𝒲ℱ (leftClear ∨ rightClear) → ⌜ pending ⌝ ↝ ⌜ ¬ pending ⌝

#gen_spec

-- Each obligation of WF1 is about one step: the step of the group is that of one of its members, and the
-- group is enabled when one of its members is
prove_temporal_by [progress]
  tclear hInit hInv
  tintro hFair
  trevert hNext hFair
  trewrite [← Lentil.and_imp]
  tapply wf1_original
  tsplit_ands
  all_goals tmonotone
  all_goals unveil_temporal
  all_goals grind

-- Each conjunction uses the same expression for both children. Scanning this premise
-- for an action step used to visit all 2^18 occurrences of True.
open Lean in
set_option maxHeartbeats 1000 in
example (_h : by_elab return (18 : Nat).repeat (fun p => mkAnd p p) (mkConst ``True)) : True := by
  run_tac Veil.Liveness.elabUnveilTemporalSplitSteps.run' #[]
  trivial

end TemporalUnveilGroups

veil module TemporalUnveilGroupMembers

individual phase : Nat
individual cnt : Nat

after_init {
  phase := 0
  cnt := 1
}

action a1 { require phase = 1; phase := 0 }
action a2 { require phase = 2; phase := 0 }
action a3 { require phase = 3; phase := 0 }
action a4 { require phase = 4; phase := 0 }
action a5 { require phase = 5; phase := 0 }
action up (n : Fin 2) { cnt := cnt + n.val + 1 }
action down {
  require cnt > 0
  cnt := cnt - 1
}

-- Only the last member is enabled, in either order of the members
temporal (only := verify) [lastEnabled] □ (⌜ phase = 5 ⌝ → Enabled (a1 ∨ a2 ∨ a3 ∨ a4 ∨ a5))
temporal (only := verify) [firstEnabled] □ (⌜ phase = 5 ⌝ → Enabled (a5 ∨ a2 ∨ a3 ∨ a4 ∨ a1))
-- A member with a parameter left open
temporal (only := verify) [openEnabled] □ (⌜ cnt > 0 ⌝ → Enabled (down ∨ up ·))
-- A guard on a group: one goal for the guard, and one for the group, whose enabledness is also unfolded
temporal (only := verify) [guardedEnabled] □ (⌜ cnt > 0 ⌝ → Enabled (⌜ cnt > 0 ⌝ ∧ (down ∨ up ·)))
temporal (only := verify) [openStep] □ (⟨ up · ⟩ → ◯ ⌜ cnt > 0 ⌝)
-- A guard in a step of several actions
temporal (only := verify) [guardedStep]
  □ (⟨ a1 ⟩ ∨ (⌜ phase = 2 ⌝ ∧ (⟨ a2 ⟩ ∨ ⟨ a3 ⟩)) → ◯ ⌜ phase = 0 ⌝)
temporal (only := verify) [guardedStepDesugared]
  □ (⟨ a1 ⟩ ∨ (⌜ phase = 2 ⌝ ∧ (⟨ a2 ⟩ ∨ ⟨ a3 ⟩)) → ◯ ⌜ phase = 0 ⌝)

#gen_spec

prove_temporal_by [lastEnabled]
  tclear * -
  tmonotone
  unveil_temporal
  grind

prove_temporal_by [firstEnabled]
  tclear * -
  tmonotone
  unveil_temporal
  grind

prove_temporal_by [openEnabled]
  tclear * -
  tmonotone
  unveil_temporal
  grind

prove_temporal_by [guardedEnabled]
  tclear * -
  tmonotone
  unveil_temporal
  all_goals grind

prove_temporal_by [openStep]
  tclear * -
  tmonotone
  unveil_temporal
  grind

prove_temporal_by [guardedStep]
  tclear * -
  tmonotone
  unveil_temporal
  all_goals grind

-- One `rcases` takes the step apart, and each case is narrowed under `on_goal`
/--
rcases h with (_ | ⟨_, (_ | _)⟩)
-/
#guard_msgs (substring := true) in
prove_temporal_by [guardedStepDesugared]
  tclear * -
  tmonotone
  set_option veil.desugarTactic true in
  unveil_temporal
  all_goals grind

-- A group in a fact of the proof
temporal (only := verify) [groupInProof] □ (⌜ cnt > 0 ⌝ → Enabled (down ∨ up ·))

prove_temporal_by [groupInProof]
  set_option veil.temporal.moduleAtoms true in
  thave h : □ (⌜ cnt > 0 ⌝ → Enabled (down ∨ up ·)) by
    tclear * -
    tmonotone
    unveil_temporal
    grind
  tassumption

end TemporalUnveilGroupMembers
