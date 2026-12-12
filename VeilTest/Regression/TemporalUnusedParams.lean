module

public import Veil

/-! The guard of `send dst` ignores `dst`, so `unveil_temporal` simplifies its enabledness
from `∃ dst, pending` to `pending`. A separate hypothesis with the same quantifier keeps its witness. -/

open Lentil

veil module TemporalUnusedParams

type node
individual pending : Bool
relation sent (n : node)

after_init {
  pending := true
  sent N := false
}

-- The guard does not read `dst`
action send (dst : node) {
  require pending
  pending := false
  sent dst := true
}

action reset {
  require ¬ pending
  pending := true
}

action forward (src dst : node) {
  require sent src
  sent dst := true
}

temporal (only := verify) [progress] 𝒲ℱ (send ·) → ⌜ pending ⌝ ↝ ⌜ ¬ pending ⌝
temporal (only := verify) [disabled] □ (¬ Enabled (send ·) → ⌜ ¬ pending ⌝)
temporal (only := verify) [quantified] (∃ _n : node, ⌜ pending ⌝) → Enabled (∃ dst : node, send dst)
temporal (only := verify) [group] ⌜ pending ⌝ → Enabled (reset ∨ send ·)
temporal (only := verify) [forwardEnabled] (∃ n : node, ⌜ sent n ⌝) →
  (Enabled (forward · ·) ∧ Enabled (∃ dst : node, ∃ src : node, forward src dst))

#gen_spec

-- The third obligation of WF1 is the enabledness `∃ dst, pending`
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

-- The premise `¬ Enabled (send ·)` is `¬ ∃ dst, pending`
prove_temporal_by [disabled]
  tclear * -
  tmonotone
  unveil_temporal
  grind

-- Only the quantifier inside `Enabled` disappears.
prove_temporal_by [quantified]
  tclear * -
  tintro h
  unveil_temporal
  obtain ⟨_, hp⟩ := h
  exact hp

prove_temporal_by [group]
  tclear * -
  tintro h
  unveil_temporal
  grind

-- Both binder orders give exactly `∃ src, sent src`.
prove_temporal_by [forwardEnabled]
  tclear * -
  tintro h
  unveil_temporal
  all_goals exact h

end TemporalUnusedParams
