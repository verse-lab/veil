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

namespace KeptMarks.X64

def prog : Program := ⸨prog|
mark_mask_asm:
  movabsq $0xfefefefefefefefe, %rcx
  xorq %rdi, %rcx
  movabsq $0x7f7f7f7f7f7f7f7f, %rax
  andq %rcx, %rax
  movabsq $0x0101010101010101, %rdx
  addq %rdx, %rax
  andq %rcx, %rax
  movabsq $0x8080808080808080, %rdx
  andq %rdx, %rax
  ret⸩

theorem correct [WellFormedLayout prog] (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "mark_mask_asm" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s (mask x)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [harg, mask, Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    rw [BitVec.xor_comm _ x, BitVec.and_comm 0x7f7f7f7f7f7f7f7f#64,
      BitVec.add_comm 0x0101010101010101#64]
    rfl

end KeptMarks.X64
