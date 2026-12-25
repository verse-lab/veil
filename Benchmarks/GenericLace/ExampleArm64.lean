module

public import CallArm64
public import Example
import Kraken.Tactics
import Kraken.AArch64.Parser

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser

@[expose] public section

namespace GenericLace.Native.Arm64

/-- Toggle the low bit, rotate the four bits, or report end of row. -/
def exampleCode : Program := ⸨prog|
lace_dispatch:
  cbz x6, lace_first
  eor x8, x6, #1
  cbz x8, lace_second
  mov x7, #0
  b lace_accept
lace_first:
  eor x7, x5, #8
  b lace_accept
lace_second:
  orr x7, xzr, x5, lsl #1
  and x7, x7, #112
  orr x7, x7, #128
  orr x8, xzr, x5, lsr #3
  and x8, x8, #8
  orr x7, x7, x8
  b lace_accept⸩

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- Both providers compute their successors by branching to lace_dispatch. -/
local macro "runDispatch " i:ident hk:ident hi:ident fr:ident hr:ident : tactic =>
  `(tactic| (
    sym => kstep 1; tactic =>
    rename_i a
    by_cases hi0 : $i = 0
    · rw [ite_eq_left (show (a == 0) = true by simp (config := { zetaDelta := true }) [($hi), hi0])]
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, rfl, $fr, $hr, $hk, $hi, ?_⟩
      simp (config := { zetaDelta := true }) [($hk), answer, Example.rows, hi0]
    rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [($hi)]; exact hi0)]
    sym => kstep 2; tactic =>
    rename_i b
    by_cases hi1 : $i = 1
    · rw [ite_eq_left (show (b == 0) = true by simp (config := { zetaDelta := true }) [($hi), hi1])]
      sym => kstep 7; tactic =>
      refine .done _ ⟨rfl, rfl, $fr, $hr, $hk, $hi, ?_⟩
      simp (config := { zetaDelta := true }) [($hk), answer, Example.rows, hi1]
      rw [BitVec.or_comm _ (128#64)]
    rw [ite_eq_right (show ¬(b == 0) = true by simp (config := { zetaDelta := true }) [($hi)]; exact hi1)]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, $fr, $hr, $hk, $hi, ?_⟩
    have iz : ($i).toNat ≠ 0 := fun h => hi0 (BitVec.eq_of_toNat_eq h)
    have io : ($i).toNat ≠ 1 := fun h => hi1 (BitVec.eq_of_toNat_eq h)
    have large : 2 ≤ ($i).toNat := by omega
    simp (config := { zetaDelta := true }) [answer, Example.rows]
    rw [List.getElem?_eq_none large]
    rfl
  ))

theorem exampleProvider [WellFormedLayout (prog exampleCode)] (orig : MachineData) :
    Provider (driver exampleCode orig) Example.keys Example.rows := by
  rintro k _ v i m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi⟩
  dsimp only at hpc hm hk hi
  subst pc m
  dsimp only [driver]
  runDispatch i hk hi fr hr

/-- Report a violation when both low bits are set, before computing the row. -/
def faultPrefix : Program := ⸨prog|
  and x8, x5, #24
  eor x8, x8, #24
  cbnz x8, lace_dispatch
  mov x7, #1
  b lace_accept⸩

def faultCode : Program := faultPrefix ++ exampleCode

theorem faultProvider [WellFormedLayout (prog faultCode)] (orig : MachineData) :
    Provider (driver faultCode orig) Example.keys Example.faultRows := by
  rintro k _ v i m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi⟩
  dsimp only at hpc hm hk hi
  subst pc m
  dsimp only [driver]
  sym => kstep 3; tactic =>
  rename_i flag
  by_cases bad : k &&& 24 = 24
  · rw [ite_eq_right (show ¬(flag != 0) = true by simp (config := { zetaDelta := true }) [hk]; exact bad)]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, Example.faultRows]
    rw [ite_eq_left (show k &&& 24#64 = 24#64 from bad)]
  rw [ite_eq_left (show (flag != 0) = true by simp (config := { zetaDelta := true }) [hk]; exact bad)]
  rw [show answer Example.faultRows k i = answer Example.rows k i by
    simp only [answer, Example.faultRows, beq_iff_eq, ite_eq_right bad]]
  runDispatch i hk hi fr hr

theorem exampleCorrect [WellFormedLayout (prog exampleCode)] :
    LaceCall exampleCode Example.keys (Example.roots.map Example.pack) Example.model :=
  implements_lace exampleCode Example.valid Example.member Example.fits Example.implements exampleProvider

/-- The same executable handles the instance with no initial states. -/
theorem emptyCorrect [WellFormedLayout (prog exampleCode)] :
    LaceCall exampleCode Example.keys [] Example.emptyModel :=
  implements_lace exampleCode Example.valid (List.nil_subset _) (by decide)
    Example.emptyImplements exampleProvider

theorem faultCorrect [WellFormedLayout (prog faultCode)] :
    LaceCall faultCode Example.keys (Example.roots.map Example.pack) Example.faultModel :=
  implements_lace faultCode Example.faultValid Example.member Example.fits Example.faultImplements faultProvider

end GenericLace.Native.Arm64

#print axioms GenericLace.Native.Arm64.exampleCorrect
#print axioms GenericLace.Native.Arm64.emptyCorrect
#print axioms GenericLace.Native.Arm64.faultCorrect
