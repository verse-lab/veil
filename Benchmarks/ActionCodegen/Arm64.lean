module

import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep
import Std.Tactic.BVDecide
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64
public import Spec

-- Call and return proof adapted from Kraken/AArch64/Examples/CallConv/AAPCS64Inc.lean.
-- See ../KeptMarks/LICENSE.kraken.
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.AAPCS64

public section

namespace ActionCodegen.Arm64

def chunk (x : BitVec 64) (n : Nat) : Int64 :=
  Int64.ofBitVec ((x >>> n) &&& 0xffff)

/-- Materialize all four literals in 16-bit chunks. Only x0 is a runtime input. -/
def prog (g v w b : BitVec 64) : Program := ⸨prog|
action_step:
  movz x1, #❰chunk g 0❱
  movk x1, #❰chunk g 16❱, lsl #16
  movk x1, #❰chunk g 32❱, lsl #32
  movk x1, #❰chunk g 48❱, lsl #48
  movz x2, #❰chunk v 0❱
  movk x2, #❰chunk v 16❱, lsl #16
  movk x2, #❰chunk v 32❱, lsl #32
  movk x2, #❰chunk v 48❱, lsl #48
  movz x3, #❰chunk w 0❱
  movk x3, #❰chunk w 16❱, lsl #16
  movk x3, #❰chunk w 32❱, lsl #32
  movk x3, #❰chunk w 48❱, lsl #48
  movz x4, #❰chunk b 0❱
  movk x4, #❰chunk b 16❱, lsl #16
  movk x4, #❰chunk b 32❱, lsl #32
  movk x4, #❰chunk b 48❱, lsl #48
  and x1, x0, x1
  and x0, x0, x3
  orr x0, x0, x4
  cmp x1, x2
  csinv x0, x0, xzr, eq
  ret⸩

private def literal (a : BitVec 64) : BitVec 64 :=
  let part := fun n => BitVec.ofInt 64 (chunk a n).toInt &&& 0xffff
  let r := part 0 <<< 0
  let r := (r.take 64 &&& ~~~(0xffff#64 <<< 16)) ||| (part 16 <<< 16)
  let r := (r.take 64 &&& ~~~(0xffff#64 <<< 32)) ||| (part 32 <<< 32)
  (r.take 64 &&& ~~~(0xffff#64 <<< 48)) ||| (part 48 <<< 48)

private theorem literal_eq (a : BitVec 64) : literal a = a := by
  simp only [literal, chunk, Int64.toInt_ofBitVec, BitVec.ofInt_toInt, BitVec.take,
    BitVec.extractLsb'_eq_self]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask (k : Nat) : (0xffff : BitVec 64).getLsbD k = decide (k < 16) := by
    change ((BitVec.allOnes 16).setWidth 64).getLsbD k = _
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    grind
  have mask' (k : Nat) : (0xffff#64).getLsbD k = decide (k < 16) := mask k
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
    BitVec.getLsbD_or, BitVec.getLsbD_and, mask, mask', hi, decide_true, Bool.true_and]
  grind

/-- For any four embedded masks and any input, the leaf returns `step` in x0,
    preserving the caller's stack pointer, saved registers and memory. -/
theorem correct (g v w b : BitVec 64) [WellFormedLayout (prog g v w b)] (x : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (prog g v w b) "action_step" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s (step g v w b x)) (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hx⟩
  let after (k : Nat) (r : Reg64s) :=
    Eventually (step1 (prog g v w b).toExecutable)
      (fun st => st.pc = ra ∧ AAPCS64.Ret 0 R ra t st.data ∧ RetU64 st.data (step g v w b x))
      ⟨{t with regs := r}, (prog g v w b).toExecutable.addrOf k⟩
  let r1 := {t.regs with X1 := UInt64.ofBitVec g}
  let r2 := {r1 with X2 := UInt64.ofBitVec v}
  let r3 := {r2 with X3 := UInt64.ofBitVec w}
  -- Step over the label and four literal loads, reducing each before the next.
  refine step_at rfl ?_
  iterate 4 refine step_at rfl ?_
  change after 5 {t.regs with X1 := UInt64.ofBitVec (literal g)}
  rw [literal_eq]
  iterate 4 refine step_at rfl ?_
  change after 9 {r1 with X2 := UInt64.ofBitVec (literal v)}
  rw [literal_eq]
  iterate 4 refine step_at rfl ?_
  change after 13 {r2 with X3 := UInt64.ofBitVec (literal w)}
  rw [literal_eq]
  iterate 4 refine step_at rfl ?_
  change after 17 {r3 with X4 := UInt64.ofBitVec (literal b)}
  rw [literal_eq]
  dsimp only [after, r1, r2, r3]
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hx,
      show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero,
      step]
    bv_normalize

end ActionCodegen.Arm64
