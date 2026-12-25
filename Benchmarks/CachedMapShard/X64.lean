module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import Spec

-- Call and return proof adapted from Kraken/X64/Examples/CallConv/SysVInc.lean.
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

public section

namespace CachedMapShard.X64

def prog : Program := ⸨prog|
cache_slot_asm:
  movabsq $0x9e3779b97f4a7c15, %rax
  imulq %rdi, %rax
  shrq $48, %rax
  ret⸩

theorem correct [WellFormedLayout prog] (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "cache_slot_asm" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s (slot x)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  rename_i count
  have he : count = 48 := by rfl
  simp only [he, show (48 == 0 : Bool) = false by decide, Bool.false_eq_true,
    show 48 < 64 by decide, show (48 == 1 : Bool) = false by decide, ↓reduceIte]
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [harg, slot, Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.mul_comm _ x]
    rfl

end CachedMapShard.X64
