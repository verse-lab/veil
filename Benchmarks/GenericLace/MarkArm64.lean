module

import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64

-- Adapted from Kraken's AAPCS64Inc and Memory examples. See ../KeptMarks/LICENSE.kraken.
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.Stack Kraken.AArch64.AAPCS64
open Std.ExtHashMap

@[expose] public section

namespace GenericLace.MarkArm64

def prog : Program := ⸨prog|
lace_mark:
  ldr x2, [x0]
  orr x3, x2, x1
  str x3, [x0]
  and x0, x2, x1
  ret⸩

/-- Kraken layout with four bytes per instruction, starting at `pc`. -/
@[instance_reducible] def placement (pc : Int64) : WellFormedLayout prog where
  start := pc
  instrSize := fun _ => 4
  instrSize_pos := fun _ => by decide
  no_overflow := by
    simp [prog, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
  unique_labels := by simp [prog, Kraken.Program.labels]

abbrev wordAt (p word : BitVec 64) : Mem 64 → Prop :=
  Eq ((Int.toBytes 8 word.toInt).At p)

/-- Mark the bits in `mask`, returning their previous values and preserving the frame. -/
theorem correct [WellFormedLayout prog] (p oldWord mask : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "lace_mark" ra
      (fun t => AAPCS64.Call 0 (wordAt p oldWord ⋆ R) ra t ∧
        ArgU64 t p ∧ t.regs.X1.toBitVec = mask)
      (fun t s => AAPCS64.Ret 0 (wordAt p (oldWord ||| mask) ⋆ R) ra t s ∧
        RetU64 s (oldWord &&& mask)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hp, hmask⟩
  simp only [Owned.zero, emp_sep, wordAt] at hmem
  have hstore := Mem.storeInt_sep p 8 (Int.toBytes 8 oldWord.toInt) R t.dmem
    ⟨hmem, Int.toBytes_length _ _⟩ (oldWord ||| mask).toInt
  sym =>
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self, hp,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact hmem
  case h_len => exact Int.toBytes_length _ _
  kstep
  case h_mem =>
    tactic =>
      simp only [BitVec.extractLsb'_eq_self, hp,
        show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero]
      exact hmem
  case h_len => exact Int.toBytes_length _ _
  kstep
  tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ?_⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [Owned.zero, emp_sep, hp, hmask,
      BitVec.extractLsb'_eq_self, BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from rfl, BitVec.add_zero,
      show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]
    exact hstore
  · simp (config := { zetaDelta := true }) only [hmask,
      BitVec.extractLsb'_eq_self, BitVec.ofInt_ofBytes_toBytes 64 8 rfl,
      show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]

end GenericLace.MarkArm64

#print axioms GenericLace.MarkArm64.placement
#print axioms GenericLace.MarkArm64.correct
