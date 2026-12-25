module

import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64
public import Spec

-- Call and return proof adapted from Kraken/AArch64/Examples/CallConv/AAPCS64Inc.lean.
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.AAPCS64

public section

namespace KeptMarks.Arm64

def prog : Program := ⸨prog|
mark_mask_asm:
  eor x0, x0, #0xfefefefefefefefe
  and x1, x0, #0x7f7f7f7f7f7f7f7f
  mov x2, #0x0101010101010101
  add x1, x1, x2
  and x0, x1, x0
  and x0, x0, #0x8080808080808080
  ret⸩

/-- The leaf returns the mask in x0, preserving the caller's stack pointer,
    saved general-purpose registers and memory. -/
theorem correct [WellFormedLayout prog] (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "mark_mask_asm" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s (mask x)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, harg,
      show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]
    rfl

end KeptMarks.Arm64
