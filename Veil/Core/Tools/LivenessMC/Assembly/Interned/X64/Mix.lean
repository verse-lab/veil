module

public import FairBits
public import FairImage
import Kraken.Tactics
import Kraken.X64.Sep

@[expose] public section

namespace GenericLasso.Interned.X64

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap

abbrev FairInputs (acc bits mask : UInt64) (R : Mem 64 → Prop) (ra : Int64)
    (t : MachineData) : Prop :=
  SysV.Call 0 R ra t ∧ t.regs.rdi = acc ∧ t.regs.rsi = bits ∧ t.regs.rdx = mask

/-- The scan is callable for any three words and returns its result in RAX
while preserving the caller's frame and callee-saved registers. -/
def FairReturns (program : Program) [WellFormedLayout program] (acc bits mask out : UInt64) : Prop :=
  (∀ ra, ∃ t, FairInputs acc bits mask emp ra t) ∧
  ∃ entry : "lasso_mix" ∈ Kraken.Program.labels program,
    ∀ R ra, CallSpec program "lasso_mix" ra (FairInputs acc bits mask R ra)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s out.toBitVec) entry

private theorem exists_fair_call (acc bits mask : UInt64) (ra : Int64) :
    ∃ t, FairInputs acc bits mask emp ra t := by
  let t : MachineData := {
    regs := { rsp := 0x10008, rdi := acc, rsi := bits, rdx := mask }
    dmem := (Int.toBytes 8 ra.toBitVec.toInt).At 0x10008 }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl, rfl⟩
  · exact show (0x10008 : Nat) % 16 = 8 by decide
  · simp only [Owned.zero, sep_emp]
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
  rintro t ⟨⟨-, hdf, hmem⟩, ha, hb, hm⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) [ha, hb, hm, mix]

end GenericLasso.Interned.X64
