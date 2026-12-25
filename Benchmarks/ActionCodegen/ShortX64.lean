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

namespace ActionCodegen.ShortX64

/-- x86-64 immediate operands on these instructions are sign-extended. -/
def imm32 (x : BitVec 64) : BitVec 64 := (x.setWidth 32).signExtend 64

private theorem imm32_eq {x : BitVec 64} (h : x.toNat < 2^31) : imm32 x = x := by
  have hm : (x.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth]
    omega
  rw [imm32, BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- A shorter leaf with no movabs instructions for states of at most 31 bits. -/
def prog (g v w b : BitVec 64) : Program := ⸨prog|
action_step:
  movq %rdi, %rax
  movq %rdi, %rcx
  andq $❰.int64 (.ofBitVec (imm32 w))❱, %rax
  andq $❰.int64 (.ofBitVec (imm32 g))❱, %rcx
  orq $❰.int64 (.ofBitVec (imm32 b))❱, %rax
  cmpq $❰.int64 (.ofBitVec (imm32 v))❱, %rcx
  movq $-1, %rdx
  cmovne %rdx, %rax
  ret⸩

/-- The state arrives in RDI. The result in RAX is the updated state or
the all-ones sentinel, and the leaf respects the SysV calling convention. -/
theorem correct (g v w b : BitVec 64) [WellFormedLayout (prog g v w b)]
    (hg : g.toNat < 2^31) (hv : v.toNat < 2^31)
    (hw : w.toNat < 2^31) (hb : b.toNat < 2^31)
    (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (prog g v w b) "action_step" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s (step g v w b x))
      (by exact List.mem_cons_self) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [harg, step,
      Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      Int64.toBitVec_ofBitVec, imm32_eq hg, imm32_eq hv, imm32_eq hw, imm32_eq hb]
    simp [BitVec.sub_eq_iff_eq_add, BitVec.zero]

end ActionCodegen.ShortX64
