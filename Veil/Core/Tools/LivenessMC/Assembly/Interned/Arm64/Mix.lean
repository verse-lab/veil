module

public import FairBits
public import FairImage
import all Kraken.Separation
import Kraken.Tactics

@[expose] public section

namespace GenericLasso.Interned.Arm64

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.AAPCS64 Kraken.AArch64.Stack
open Std.ExtHashMap

abbrev FairInputs (acc bits mask : UInt64) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) : Prop :=
  AAPCS64.Call 0 R ra t ∧ t.regs.X0 = acc ∧ t.regs.X1 = bits ∧ t.regs.X2 = mask

/-- The scan is callable for any three words and returns its result in X0
while preserving the caller's frame and callee-saved registers. -/
def FairReturns (program : Program) [WellFormedLayout program] (acc bits mask out : UInt64) : Prop :=
  (∀ ra, ∃ t, FairInputs acc bits mask emp ra t) ∧
  ∃ entry : "lasso_mix" ∈ Kraken.Program.labels program,
    ∀ R ra, CallSpec program "lasso_mix" ra (FairInputs acc bits mask R ra)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s out.toBitVec) entry

private theorem exists_fair_call (acc bits mask : UInt64) (ra : Int64) :
    ∃ t, FairInputs acc bits mask emp ra t := by
  let t : MachineData := {
    regs := { SP := 0x10000, X30 := .ofBitVec ra.toBitVec, X0 := acc, X1 := bits, X2 := mask }
    dmem := ∅ }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl, rfl⟩
  · exact show (0x10000 : Nat) % 16 = 0 by decide
  · simp only [Owned.zero, emp_sep]
    rfl

#guard_msgs (drop info) in
set_option maxHeartbeats 1000000 in
theorem fair_returns :
    letI := FairImage.layout
    ∀ acc bits mask, FairReturns FairImage.code acc bits mask (mix acc bits mask) := by
  letI := FairImage.layout
  intro acc bits mask
  have entry : "lasso_mix" ∈ Kraken.Program.labels FairImage.code := .head _
  refine ⟨exists_fair_call acc bits mask, entry, ?_⟩
  intro R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, ha, hb, hm⟩
  sym => kstep; tactic =>
  refine Eventually.done _
    ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hmem⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) [ha, hb, hm, mix]

end GenericLasso.Interned.Arm64
