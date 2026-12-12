module

public import Veil

/-! `unveil_temporal_wp` unveils the step of an action through the WP of the action, so the goals
have no frame. `trace.veil.unveilTemporalWp` shows which goals got a WP. -/

veil module TemporalStepWp

function cmd : Fin 2 → Nat
individual noise : Nat

after_init { cmd I := 0; noise := 0 }

action write (i : Fin 2) {
  require cmd i = 1
  cmd i := 0
  noise := *
}
action other (i : Fin 2) {
  if i = 0 then noise := 1 else noise := 2
}

temporal (only := verify) [preserve] ∀ i : Fin 2, □ (⌜ cmd i = 1 ⌝ → ◯ ⌜ cmd i = 1 ∨ cmd i = 0 ⌝)
temporal (only := verify) [written] ∀ i : Fin 2, □ (⟨write i⟩ → ◯ ⌜ cmd i = 0 ⌝)
temporal (only := verify) [writtenNext] ∀ i : Fin 2, □ (⟨write i⟩ → ◯ ⌜ cmd i = 0 ⌝)
temporal (only := verify) [givenPost] □ (◯ ⌜ noise = 7 ⌝ → ◯ ⌜ noise > 0 ⌝)

#gen_spec

-- Two action WPs. The observed index may differ from the index chosen by NextStep.
/-- trace: [veil.unveilTemporalWp] WP for 2 of 2 goals -/
#guard_msgs in
prove_temporal_by [preserve]
  tclear * - hNext
  tintro i
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  · grind
  · grind

-- A named step supplies both the action and its argument.
/-- trace: [veil.unveilTemporalWp] WP for 1 of 1 goals -/
#guard_msgs in
prove_temporal_by [written]
  tclear * -
  tintro i
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  grind

-- The second obligation of WF1 also has `NextStep`. The step of `write i` implies it.
/--
trace: [veil.unveilTemporalWp] cleared hNext: the step h implies it
[veil.unveilTemporalWp] WP for 1 of 1 goals
-/
#guard_msgs in
prove_temporal_by [writtenNext]
  tclear * - hNext
  tintro i
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  grind

-- The havoc in `write` permits zero. The proof needs the premise about the post-state, so no
-- step gets a WP.
/--
trace: [veil.unveilTemporalWp] relational route for write: premise h mentions the post-state s' of step
[veil.unveilTemporalWp] relational route for other: premise h mentions the post-state s' of step
[veil.unveilTemporalWp] relational route for the whole goal: no goal gets a WP: premise h mentions the post-state s' of step
-/
#guard_msgs in
prove_temporal_by [givenPost]
  tclear * - hNext
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  grind

end TemporalStepWp

veil module TemporalStepWpGhost

type node
relation r : node → Bool
individual cnt : Nat
immutable individual home : node

after_init { r N := false; cnt := 0 }

ghost relation marked (n : node) := r n = true ∧ cnt > 0
ghost relation markedOr (n : node) := r n = true ∨ cnt > 5

action mark (n : node) {
  require r n = false
  r n := true
  cnt := cnt + 1
}
action bump (n : node) {
  require marked n
  require n ≠ home
  cnt := cnt + 1
}
action touch (n : node) {
  require r n = true
  r n := true
}

invariant [countsMarks] ∀ n, r n = true → cnt > 0

temporal (only := verify) [stays] ∀ n : node, □ (⌜ marked n ⌝ → ◯ ⌜ marked n ⌝)
temporal (only := verify) [staysOr] ∀ n : node, □ (⌜ r n ⌝ → ◯ ⌜ markedOr n ⌝)
temporal (only := verify) [bumped] ∀ n : node, □ (⟨bump n⟩ → ◯ ⌜ cnt > 1 ⌝)
temporal (only := verify) [counted] ∀ n : node, □ (⌜ r n ⌝ → ◯ ⌜ cnt > 0 ⌝)

#gen_spec

-- A ghost relation in the premise and in the post-state formula. The conjunction in the
-- post-state formula becomes two goals, each with a goal per action.
prove_temporal_by [stays]
  tclear * - hNext
  tintro n
  tmonotone
  unveil_temporal_wp
  all_goals grind

-- A ghost relation in the post-state formula, which no split unfolds.
prove_temporal_by [staysOr]
  tclear * - hNext
  tintro n
  tmonotone
  unveil_temporal_wp
  all_goals grind

-- A ghost relation in the guard of the action.
/-- trace: [veil.unveilTemporalWp] WP for 1 of 1 goals -/
#guard_msgs in
prove_temporal_by [bumped]
  tclear * -
  tintro n
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  grind

-- An invariant as a premise. `touch` keeps `cnt`, so its goal needs the invariant.
/-- trace: [veil.unveilTemporalWp] WP for 3 of 3 goals -/
#guard_msgs in
prove_temporal_by [counted]
  tclear * - hNext hInv
  tintro n
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  all_goals grind

end TemporalStepWpGhost

veil module TemporalNativeStepWp

individual counter : Nat
after_init { counter := 0 }
action inc { counter := counter + 1 }
transition keep { counter' = counter }

temporal (only := verify) [mono] ∀ k : Nat, □ (⌜ k ≤ counter ⌝ → ◯ ⌜ k ≤ counter ⌝)
temporal (only := verify) [monoDesugared] ∀ k : Nat, □ (⌜ k ≤ counter ⌝ → ◯ ⌜ k ≤ counter ⌝)

#gen_spec

-- `inc` gets a WP. The native transition `keep` has none, so its goal is unveiled by the
-- relational route, which leaves the step of a native transition to the proof.
/--
trace: [veil.unveilTemporalWp] relational route for keep: premise step is a step of the native transition `keep`, which has no WP
[veil.unveilTemporalWp] WP for 1 of 2 goals
-/
#guard_msgs in
prove_temporal_by [mono]
  tclear * - hNext
  tintro k
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  · grind
  · simp +instances [keep.ext.tr, id, nextSimp] at step
    grind

-- The desugaring replays the WP step, then the relational route on the goal of `keep`.
/--
__veil_temporal_step_wp
    on_goal 2 =>
-/
#guard_msgs (substring := true) in
prove_temporal_by [monoDesugared]
  tclear * - hNext
  tintro k
  tmonotone
  set_option veil.desugarTactic true in
  unveil_temporal_wp
  · grind
  · simp +instances [keep.ext.tr, id, nextSimp] at step
    grind

end TemporalNativeStepWp

veil module TemporalStepWpChain

individual counter : Nat
after_init { counter := 0 }
action inc { counter := counter + 1 }
action zero { counter := 0 }
transition keep { counter' = counter }

temporal (only := verify) [forward] □ (⟨inc⟩ → ◯ (⟨zero⟩ → ◯ ⌜ counter = 0 ⌝))
temporal (only := verify) [reverse] □ ((◯ ⟨zero⟩) → (⟨inc⟩ → ◯ ◯ ⌜ counter = 0 ⌝))
temporal (only := verify) [twoIncs] □ (⌜ counter = 0 ⌝ → ⟨inc⟩ → ◯ (⟨inc⟩ → ◯ ⌜ counter = 2 ⌝))
temporal (only := verify) [twoIncsReverse] □ ((◯ ⟨inc⟩) → ⌜ counter = 0 ⌝ → ⟨inc⟩ → ◯ ◯ ⌜ counter = 2 ⌝)
temporal (only := verify) [lastNative] □ (⌜ counter = 0 ⌝ → ⟨inc⟩ → ◯ (⟨keep⟩ → ◯ ⌜ counter = 1 ⌝))
temporal (only := verify) [firstNative] □ (⌜ counter = 0 ⌝ → ⟨keep⟩ → ◯ (⟨inc⟩ → ◯ ⌜ counter = 1 ⌝))

#gen_spec

-- Two steps in a row: the WP of the last step first, whatever the order of the premises.
/-- trace: [veil.unveilTemporalWp] WP for 1 of 1 goals -/
#guard_msgs in
prove_temporal_by [forward]
  tclear * -
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp

/-- trace: [veil.unveilTemporalWp] WP for 1 of 1 goals -/
#guard_msgs in
prove_temporal_by [reverse]
  tclear * -
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp

-- The goal needs both steps, so neither may stay folded.
/-- trace: [veil.unveilTemporalWp] WP for 1 of 1 goals -/
#guard_msgs in
prove_temporal_by [twoIncs]
  tclear * -
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  grind

/-- trace: [veil.unveilTemporalWp] WP for 1 of 1 goals -/
#guard_msgs in
prove_temporal_by [twoIncsReverse]
  tclear * -
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  grind

-- A native transition in the chain has no WP, so the relational route unveils the goal.
/--
trace: [veil.unveilTemporalWp] relational route for the whole goal: no goal gets a WP: premise h_2 is a step of the native transition `keep`, which has no WP
-/
#guard_msgs in
prove_temporal_by [lastNative]
  tclear * -
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  simp +instances [keep.ext.tr, id, nextSimp] at *
  grind

/--
trace: [veil.unveilTemporalWp] relational route for the whole goal: no goal gets a WP: a step is left after the WP of a later one: premise h_1 is a step of the native transition `keep`, which has no WP
-/
#guard_msgs in
prove_temporal_by [firstNative]
  tclear * -
  tmonotone
  set_option trace.veil.unveilTemporalWp true in
  unveil_temporal_wp
  simp +instances [keep.ext.tr, id, nextSimp] at *
  grind

end TemporalStepWpChain
