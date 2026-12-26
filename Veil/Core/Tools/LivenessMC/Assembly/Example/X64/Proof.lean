import Common
import LassoImage
import ReturnX64
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64 Kraken.X64.Stack
open GenericLasso.X64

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
  rintro t ⟨⟨-, hdf, hmem⟩, hk, hi⟩
  sym => kstep 2; tactic =>
  rename_i a _

  have zero : (a == BitVec.zero 64) = true ↔ i = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi]
  simp only [zero]
  split
  · sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) [*, next]
  sym => kstep 2; tactic =>
  rename_i b _
  have one : (b == BitVec.zero 64) = true ↔ i = 1#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi, BitVec.sub_eq_iff_eq_add]
  simp only [one]
  split
  -- Run each branch through RET and restore the caller's stack.
  all_goals
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) [*, next, BitVec.add_comm]

end Submission
