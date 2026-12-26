import Predicates
import LabelImage
import ReturnArm64
import Kraken.Tactics

open Kraken.AArch64
open GenericLasso.Arm64

namespace Submission

-- Discharge the same return convention on each control path.
local macro "returnLabel " hlr:ident hmem:ident : tactic =>
  `(tactic|
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, $hmem⟩, ?_⟩
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, ($hlr)]
      exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
    · simp (config := { zetaDelta := true }) [*, label])

#guard_msgs (drop info) in
set_option maxHeartbeats 1000000 in
theorem label_provider :
    letI := LabelImage.layout
    ∀ k i, ReturnsAt "lasso_label" LabelImage.code k i (label k i) := by
  letI := LabelImage.layout
  intro k i
  have entry : "lasso_label" ∈ Kraken.Program.labels LabelImage.code := .head _
  refine ⟨exists_call k i, entry, ?_⟩
  intro R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hk, hi⟩
  sym => kstep 1; tactic =>
  rename_i a

  have zero : (a == 0) = true ↔ i = 0#64 := by
    simp (config := { zetaDelta := true }) [hi]
  simp only [zero]
  split
  · returnLabel hlr hmem
  · sym => kstep 2; tactic =>
    rename_i b
    have readyHigh : (b == 0) = true ↔ i = 2#64 := by
      simp (config := { zetaDelta := true }) [hi, BitVec.sub_eq_iff_eq_add]
    simp only [readyHigh]
    split
    case isFalse => returnLabel hlr hmem
    sym => kstep 3; tactic =>
    rename_i c
    have missing : (c != 0) = true ↔ k &&& 3#64 ≠ 3#64 := by
      simp (config := { zetaDelta := true }) [hk, BitVec.sub_eq_iff_eq_add]
    simp only [missing]
    split
    case' isFalse => rename_i both; simp at both
    all_goals returnLabel hlr hmem

end Submission
