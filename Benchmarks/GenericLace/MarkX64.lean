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

namespace GenericLace.MarkX64

def prog : Program := ⸨prog|
lace_mark:
  movq (%rdi), %rax
  movq %rax, %rcx
  orq %rsi, %rcx
  movq %rcx, (%rdi)
  andq %rsi, %rax
  ret⸩

@[instance_reducible] def placement (pc : Int64) : WellFormedLayout prog where
  start := pc
  instrSize i := if i = 6 then 1 else 3
  instrSize_pos i := by split <;> decide
  no_overflow := by
    simp [prog, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
  unique_labels := by decide +kernel

abbrev word (ptr value : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 value.toInt).At ptr)

/-- Set the selected bits and return their old values. All other memory
belongs to the caller's frame or to the System V return slot. -/
theorem correct [WellFormedLayout prog] (ptr old mask : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "lace_mark" ra
      (fun t => SysV.Call 0 (word ptr old ⋆ R) ra t ∧
        ArgU64 t ptr ∧ t.regs.rsi.toBitVec = mask)
      (fun t s => SysV.Ret 0 (word ptr (old ||| mask) ⋆ R) ra t s ∧
        RetU64 s (old &&& mask)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, rfl, rfl⟩
  simp only [Owned.zero, emp_sep] at hmem
  rw [sep_comm_l] at hmem
  have hstore := Mem.storeInt_sep t.regs.rdi.toBitVec 8 _ _ t.dmem
    ⟨hmem, Int.toBytes_length _ _⟩ (old ||| t.regs.rsi.toBitVec).toInt
  rw [sep_comm_l] at hstore
  sym =>
  kstep 1
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hmem
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem => tactic => simp (config := { zetaDelta := true }); exact hmem
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem =>
    tactic =>
      simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
        BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofNat_toNat,
        BitVec.ofInt_toInt, BitVec.ofInt_ofNat, BitVec.add_zero, Nat.shiftRight_zero,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl]
      exact hstore
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      BitVec.setWidth_eq, BitVec.ofNat_uInt64ToNat, BitVec.ofNat_toNat,
      BitVec.ofInt_toInt, BitVec.ofInt_ofNat, BitVec.add_zero, Nat.shiftRight_zero,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, Owned.zero, emp_sep]
    exact Owned.intro hstore (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end GenericLace.MarkX64

#print axioms GenericLace.MarkX64.correct
