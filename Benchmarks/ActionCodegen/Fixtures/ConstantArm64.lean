module

import Kraken.AArch64.Parser
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64

-- Call and return proof adapted from Kraken/AArch64/Examples/CallConv/AAPCS64Inc.lean.
-- See ../../KeptMarks/LICENSE.kraken.
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.AAPCS64

@[expose] public section

namespace SubmissionArm64

def chunk (x : BitVec 64) (n : Nat) : Int64 :=
  Int64.ofBitVec ((x >>> n) &&& 0xffff)

/-- A standalone AAPCS64 leaf returning an arbitrary embedded 64-bit constant. -/
def program (value : BitVec 64) : Program := ⸨prog|
actions:
  movz x0, #❰chunk value 0❱
  movk x0, #❰chunk value 16❱, lsl #16
  movk x0, #❰chunk value 32❱, lsl #32
  movk x0, #❰chunk value 48❱, lsl #48
  ret⸩

theorem layout (value : BitVec 64) : Nonempty (WellFormedLayout (program value)) := by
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

theorem returns (value : BitVec 64) [WellFormedLayout (program value)] (x : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (program value) "actions" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s value) (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, -⟩
  -- Step through the entry label, the four wide moves, and RET.
  iterate 6 refine step_at rfl ?_
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, literal_eq value⟩
  change Int64.ofInt (t.regs.X30.toBitVec.take 64).toInt = ra
  simp only [BitVec.take, BitVec.extractLsb'_eq_self, hlr]
  exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])

end SubmissionArm64
