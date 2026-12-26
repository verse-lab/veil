import Common
import LassoImage
import ReturnArm64
import Kraken.Tactics

open Kraken.AArch64
open GenericLasso.Arm64

namespace Submission

#guard_msgs (drop info) in
set_option maxHeartbeats 1000000 in
theorem provider :
    letI := LassoImage.layout
    ∀ k i, Returns LassoImage.code k i (next k i) := by
  letI := LassoImage.layout
  intro k i
  have entry : "lasso_next" ∈ Kraken.Program.labels LassoImage.code := .head _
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
  · sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hmem⟩, ?_⟩
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
      exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
    · simp (config := { zetaDelta := true }) [*, next]
  sym => kstep 2; tactic =>
  rename_i b
  have one : (b == 0) = true ↔ i = 1#64 := by
    simp (config := { zetaDelta := true }) [hi, BitVec.sub_eq_iff_eq_add]
  simp only [one]
  split
  -- Run each branch through RET to the caller's link address.
  all_goals
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hmem⟩, ?_⟩
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
      exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
    · simp (config := { zetaDelta := true }) [*, next]

end Submission
