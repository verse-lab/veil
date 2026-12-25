import Fixtures.Owner
import LaceX64
import Fixtures.ConstantX64
import Fixtures.ThresholdX64
import Fixtures.Verdict

open LaceSpec ExampleOwner
namespace AcceptanceX64

/-- An independent program implements all actions for all states of the chosen model. -/
theorem actions_correct : ImplementsWordActions model X64 format (SubmissionX64.program 1) := by
  refine ⟨fun _ => 1, fun s => ⟨?_, rfl⟩⟩
  refine ⟨SubmissionX64.layout 1, .head _, ?_⟩
  intro placement R ra
  exact @SubmissionX64.returns 1 placement (format.encode s) R ra

#print axioms actions_correct
#check word_actions_preserve_lace model X64 actions_correct

/-- The caller only requests the verdict. The proof covers all 64-bit fuel values. -/
theorem checker_verdict_correct : ReturnsLaceVerdict model X64 (ThresholdX64.program 3) := by
  intro fuel
  rw [verdict_eq]
  refine ⟨ThresholdX64.layout 3, .head _, ?_⟩
  intro placement R ra
  exact @ThresholdX64.returns 3 placement fuel R ra

#print axioms checker_verdict_correct

/-- The owner fixes the decoder. This submission also proves the exact count
of distinct states. Its code is free to skip search entirely. -/
theorem checker_result_correct :
    ReturnsLaceResult model X64 (decodeCleanCount model) (ThresholdX64.completion 3) := by
  intro fuel
  refine ⟨if 3 ≤ fuel then 3 else 0, ?_, ?_⟩
  · refine ⟨ThresholdX64.completion_layout 3, .head _, ?_⟩
    intro placement R ra
    exact @ThresholdX64.completion_returns 3 placement fuel R ra
  · rw [result_eq]
    split <;> rfl

#print axioms checker_result_correct

end AcceptanceX64
