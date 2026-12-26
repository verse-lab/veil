import Predicates
import LabelImage
import ReturnX64
import Kraken.Tactics
import Kraken.X64.Sep

open Kraken.X64 Kraken.X64.Stack
open GenericLasso.X64

namespace Submission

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
  sym => kstep 3; tactic =>
  rename_i a _

  have zero : (a == BitVec.zero 64) = true ↔ i = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi]
  simp only [zero]
  split
  · sym => kstep 2; tactic =>
    -- SHL by two leaves AF and OF unspecified. Neither flag is read.
    rename_i count
    have shift : count = 2 := rfl
    simp only [shift, show 2 < 64 by decide, show (2 == (0 : Nat)) = false by decide,
      show (2 == (1 : Nat)) = false by decide, Bool.false_eq_true, ite_true, ite_false]
    intro af oflag
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) [*, label]
      rw [BitVec.add_comm]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftLeft_eq]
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
    · simp (config := { zetaDelta := true }) [*, label]

end Submission
