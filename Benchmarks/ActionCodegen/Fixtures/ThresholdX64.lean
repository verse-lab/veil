module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

@[expose] public section

namespace ThresholdX64

/-- Return 1 precisely when the unsigned input in RDI is at least k. -/
def program (k : BitVec 64) : Program := ⸨prog|
lace:
  xorl %eax, %eax
  movabsq $❰.int64 (.ofBitVec k)❱, %rcx
  cmpq %rcx, %rdi
  setae %al
  ret⸩

theorem layout (k : BitVec 64) : Nonempty (WellFormedLayout (program k)) := by
  exact ⟨{
    start := 0
    instrSize := fun i => match i with | 1 => 2 | 2 => 10 | 3 | 4 => 3 | _ => 1
    instrSize_pos := fun i => by split <;> decide
    no_overflow := by
      simp [program, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
    unique_labels := by simp [program, Kraken.Program.labels]
  }⟩

private theorem noBorrow (x k : BitVec 64) :
    (x - k).unsigned = x.unsigned - k.unsigned ↔ k ≤ x := by
  simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.le_def]
  omega

-- Call and return proofs adapted from Kraken/X64/Examples/CallConv/SysVInc.lean.
theorem returns (k : BitVec 64) [WellFormedLayout (program k)]
    (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (program k) "lace" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s (if k ≤ x then 1 else 0))
      (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [harg, Int64.toBitVec_ofBitVec,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    by_cases hle : k ≤ x <;> simp [bne, Bool.beq_eq_decide_eq, noBorrow, hle] <;> rfl

/-- Return k when the unsigned input reaches the threshold, and zero otherwise. -/
def completion (k : BitVec 64) : Program := ⸨prog|
lace:
  xorl %eax, %eax
  movabsq $❰.int64 (.ofBitVec k)❱, %rcx
  cmpq %rcx, %rdi
  cmovae %rcx, %rax
  ret⸩

theorem completion_layout (k : BitVec 64) : Nonempty (WellFormedLayout (completion k)) := by
  exact ⟨{
    start := 0
    instrSize := fun i => match i with | 1 => 2 | 2 => 10 | 3 => 3 | 4 => 4 | _ => 1
    instrSize_pos := fun i => by split <;> decide
    no_overflow := by
      simp [completion, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
    unique_labels := by simp [completion, Kraken.Program.labels]
  }⟩

theorem completion_returns (k : BitVec 64) [WellFormedLayout (completion k)]
    (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (completion k) "lace" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s (if k ≤ x then k else 0))
      (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [harg, Int64.toBitVec_ofBitVec,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp [bne, Bool.beq_eq_decide_eq, noBorrow]

end ThresholdX64
