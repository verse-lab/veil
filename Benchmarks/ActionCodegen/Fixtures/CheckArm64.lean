import Fixtures.Owner
import LaceArm64
import Fixtures.ConstantArm64
import Fixtures.ThresholdArm64
import Fixtures.Verdict

open LaceSpec ExampleOwner
namespace AcceptanceArm64

/-- An independent program implements all actions for all states of the chosen model. -/
theorem actions_correct : ImplementsWordActions model Arm64 format (SubmissionArm64.program 1) := by
  refine ⟨fun _ => 1, fun s => ⟨?_, rfl⟩⟩
  refine ⟨SubmissionArm64.layout 1, .head _, ?_⟩
  intro placement R ra
  exact @SubmissionArm64.returns 1 placement (format.encode s) R ra

#print axioms actions_correct
#check word_actions_preserve_lace model Arm64 actions_correct

/-- The caller only requests the verdict. The proof covers all 64-bit fuel values. -/
theorem checker_verdict_correct : ReturnsLaceVerdict model Arm64 (ThresholdArm64.program 3) := by
  intro fuel
  rw [verdict_eq]
  refine ⟨ThresholdArm64.layout 3, .head _, ?_⟩
  intro placement R ra
  exact @ThresholdArm64.returns 3 placement fuel R ra

#print axioms checker_verdict_correct

/-- The owner fixes the decoder. This submission also proves the exact count
of distinct states. Its code is free to skip search entirely. -/
theorem checker_result_correct :
    ReturnsLaceResult model Arm64 (decodeCleanCount model) (ThresholdArm64.completion 3) := by
  intro fuel
  refine ⟨if 3 ≤ fuel then 3 else 0, ?_, ?_⟩
  · refine ⟨ThresholdArm64.completion_layout 3, .head _, ?_⟩
    intro placement R ra
    exact @ThresholdArm64.completion_returns 3 placement fuel R ra
  · rw [result_eq]
    split <;> rfl

#print axioms checker_result_correct

end AcceptanceArm64
