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

namespace ActionCodegen.X64

/-- Specialize an action by embedding its masks and values directly in the code. -/
def prog (g v w b : BitVec 64) : Program := ⸨prog|
action_step:
  movabsq $❰.int64 (.ofBitVec w)❱, %rax
  andq %rdi, %rax
  movabsq $❰.int64 (.ofBitVec b)❱, %rcx
  orq %rcx, %rax
  movabsq $❰.int64 (.ofBitVec g)❱, %rcx
  andq %rdi, %rcx
  movabsq $❰.int64 (.ofBitVec v)❱, %rdx
  cmpq %rdx, %rcx
  movq $-1, %rdx
  cmovne %rdx, %rax
  ret⸩

/-- The state arrives in RDI. The result in RAX is the updated state or
the all-ones sentinel, and the leaf respects the SysV calling convention. -/
theorem correct (g v w b : BitVec 64) [WellFormedLayout (prog g v w b)]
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
      Int64.toBitVec_ofBitVec]
    simp [BitVec.sub_eq_iff_eq_add, BitVec.and_comm g x, BitVec.and_comm w x, BitVec.zero]

end ActionCodegen.X64
