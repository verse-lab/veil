module

import Kraken.AArch64.Parser
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64

-- Call and return proof adapted from Kraken/AArch64/Examples/CallConv/AAPCS64Inc.lean.
-- See ../../KeptMarks/LICENSE.kraken.
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.AAPCS64

@[expose] public section

namespace ThresholdArm64

def chunk (x : BitVec 64) (n : Nat) : Int64 :=
  Int64.ofBitVec ((x >>> n) &&& 0xffff)

/-- A standalone AAPCS64 leaf testing an unsigned input against a 64-bit threshold. -/
def program (k : BitVec 64) : Program := ⸨prog|
lace:
  movz x1, #❰chunk k 0❱
  movk x1, #❰chunk k 16❱, lsl #16
  movk x1, #❰chunk k 32❱, lsl #32
  movk x1, #❰chunk k 48❱, lsl #48
  cmp x0, x1
  cset x0, cs
  ret⸩

theorem layout (k : BitVec 64) : Nonempty (WellFormedLayout (program k)) := by
  exact ⟨{ start := 0, instrSize := fun _ => 4, instrSize_pos := fun _ => by decide,
           no_overflow := by simp [program, Kraken.Program.size, List.mapIdx,
             List.mapIdx.go, Kraken.Layout.size],
           unique_labels := by simp [program, Kraken.Program.labels] }⟩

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

-- CMP sets carry precisely when subtraction needs no unsigned borrow.
private theorem carry (x k : BitVec 64) :
    ((x - k).unsigned == x.unsigned - k.unsigned) = decide (k ≤ x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.le_def]
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  omega

private theorem return_pc {lr : UInt64} {ra : Int64} (h : lr.toBitVec = ra.toBitVec) :
    Int64.ofInt (lr.toBitVec.take 64).toInt = ra := by
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, h]
  exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])

theorem returns (k : BitVec 64) [WellFormedLayout (program k)] (x : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (program k) "lace" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s (if k ≤ x then 1 else 0))
      (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hx⟩
  -- Step through the entry label, the four wide moves, CMP, CSET, and RET.
  iterate 8 refine step_at rfl ?_
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · exact return_pc hlr
  · let lhs := t.regs.X0.toBitVec.take 64
    let rhs := (literal k).take 64 <<< 0
    change (if !((lhs - rhs).unsigned == lhs.unsigned - rhs.unsigned)
      then (0#64).take 64 else (0#64).take 64 + 1) = _
    simp only [lhs, rhs, BitVec.take, BitVec.extractLsb'_eq_self, BitVec.shiftLeft_zero,
      literal_eq, hx, carry]
    by_cases h : k ≤ x <;> simp [h]

/-- Return the threshold itself when the unsigned input reaches it, and zero otherwise. -/
def completion (k : BitVec 64) : Program := ⸨prog|
lace:
  movz x1, #❰chunk k 0❱
  movk x1, #❰chunk k 16❱, lsl #16
  movk x1, #❰chunk k 32❱, lsl #32
  movk x1, #❰chunk k 48❱, lsl #48
  cmp x0, x1
  csel x0, x1, xzr, cs
  ret⸩

theorem completion_layout (k : BitVec 64) : Nonempty (WellFormedLayout (completion k)) := by
  exact ⟨{ start := 0, instrSize := fun _ => 4, instrSize_pos := fun _ => by decide,
           no_overflow := by simp [completion, Kraken.Program.size, List.mapIdx,
             List.mapIdx.go, Kraken.Layout.size],
           unique_labels := by simp [completion, Kraken.Program.labels] }⟩

theorem completion_returns (k : BitVec 64) [WellFormedLayout (completion k)] (x : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (completion k) "lace" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s (if k ≤ x then k else 0))
      (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hx⟩
  -- Step through the entry label, the four wide moves, CMP, CSEL, and RET.
  iterate 8 refine step_at rfl ?_
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · exact return_pc hlr
  · let lhs := t.regs.X0.toBitVec.take 64
    let rhs := (literal k).take 64 <<< 0
    change (if ((lhs - rhs).unsigned == lhs.unsigned - rhs.unsigned)
      then (literal k).take 64 else (0#64).take 64) = _
    simp only [lhs, rhs, BitVec.take, BitVec.extractLsb'_eq_self, BitVec.shiftLeft_zero,
      literal_eq, hx, carry, decide_eq_true_eq]
    rfl

end ThresholdArm64
