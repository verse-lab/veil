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

namespace CachedMapShard.Arm64

def prog : Program := ⸨prog|
cache_slot_asm:
  mul x0, x0, x1
  lsr x0, x0, #48
  ret⸩

private theorem narrow (x : BitVec 64) :
    ((x >>> 48).extractLsb' 0 16).setWidth 64 = x >>> 48 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem correct [WellFormedLayout prog] (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "cache_slot_asm" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x ∧ t.regs.X1.toBitVec = 0x9e3779b97f4a7c15)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s (slot x)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, harg, hmul⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [harg, hmul, slot, BitVec.extractLsb'_eq_self,
      BitVec.add_zero, ite_eq_left (show 48 ≤ 63 by decide)]
    exact narrow _

end CachedMapShard.Arm64
