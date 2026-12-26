import Predicates
import LabelImage
import ReturnX64
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64 Kraken.X64.Stack
open GenericLasso.X64

namespace Submission

-- Discharge the same return convention on each control path.
local macro "returnLabel " hdf:ident hmem:ident : tactic =>
  `(tactic|
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, $hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro $hmem (Int.toBytes_length _ _)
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
  rintro t ⟨⟨-, hdf, hmem⟩, hk, hi⟩
  sym => kstep 2; tactic =>
  rename_i a _

  have zero : (a == BitVec.zero 64) = true ↔ i = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi]
  simp only [zero]
  split
  · returnLabel hdf hmem
  · sym => kstep 2; tactic =>
    rename_i b _
    have readyHigh : (b == BitVec.zero 64) = true ↔ i = 2#64 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, hi, BitVec.sub_eq_iff_eq_add]
    simp only [readyHigh]
    split
    case isFalse => returnLabel hdf hmem
    sym => kstep 4; tactic =>
    rename_i c _
    have missing : (!(c == BitVec.zero 64)) = true ↔ k &&& 3#64 ≠ 3#64 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, hk, BitVec.sub_eq_iff_eq_add]
    simp only [missing]
    split
    case' isFalse => rename_i both; simp at both
    all_goals returnLabel hdf hmem

end Submission
