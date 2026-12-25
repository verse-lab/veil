module

public import Example
public import CallX64
import Kraken.X64.Parser
import Kraken.Tactics

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser

@[expose] public section

namespace GenericLace.Native.X64

/-- Check the invariant before computing a row. -/
def faultPrefix : Program := ⸨prog|
  movq %r9, %rax
  andq $24, %rax
  cmpq $24, %rax
  jnz lace_dispatch
  movq $1, %rax
  jmp lace_accept⸩

/-- Toggle the low bit, rotate the four bits, or report end of row. -/
def exampleCode : Program := ⸨prog|
lace_dispatch:
  cmpq $0, %r10
  jz lace_toggle
  cmpq $1, %r10
  jz lace_rotate
  movq $0, %rax
  jmp lace_accept
lace_toggle:
  movq %r9, %rax
  xorq $8, %rax
  jmp lace_accept
lace_rotate:
  movq %r9, %rax
  addq %rax, %rax
  andq $112, %rax
  movq %r9, %r11
  shrq $3, %r11
  andq $8, %r11
  orq %r11, %rax
  orq $128, %rax
  jmp lace_accept⸩

def faultCode := faultPrefix ++ exampleCode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem rotate (k : W) :
    (BitVec.ofNat 64 ((k.toNat + k.toNat) % 2^64) &&& 112#64 |||
        BitVec.ofNat 64 ((k.toNat >>> 3) % 2^64) &&& 8#64 |||
      128#64) = (128#64 ||| k <<< 1 &&& 112#64 ||| k >>> 3 &&& 8#64) := by
  have dbl : BitVec.ofNat 64 ((k.toNat + k.toNat) % 2^64) = k <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq, Nat.mul_two]
  have shr : BitVec.ofNat 64 ((k.toNat >>> 3) % 2^64) = k >>> 3 := by
    apply BitVec.eq_of_toNat_eq
    simp
    exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) k.isLt
  rw [dbl, shr, BitVec.or_comm _ (128#64), BitVec.or_assoc]

/-- Both providers compute their successors by branching to lace_dispatch. -/
local macro "runDispatch " k:ident i:ident hk:ident hi:ident fr:ident hr:ident : tactic =>
  `(tactic| (
    sym => kstep 2; tactic =>
    rename_i a _
    by_cases hi0 : $i = 0
    · simp only [show (a == BitVec.zero 64) = true by
        simp (config := { zetaDelta := true }) [BitVec.zero, ($hi)]
        exact hi0, ite_true]
      sym => kstep 3; tactic =>
      refine .done _ ⟨rfl, rfl, $fr, $hr, $hk, $hi, ?_⟩
      simp (config := { zetaDelta := true }) [($hk), answer, Example.rows, hi0]
    simp only [show (a == BitVec.zero 64) = false by
      simp (config := { zetaDelta := true }) [BitVec.zero, ($hi)]
      exact hi0, Bool.false_eq_true, ite_false]
    sym => kstep 2; tactic =>
    rename_i b _
    by_cases hi1 : $i = 1
    · simp only [show (b == BitVec.zero 64) = true by
        simp (config := { zetaDelta := true }) [BitVec.zero, ($hi), BitVec.sub_eq_iff_eq_add]
        exact hi1, ite_true]
      sym => kstep 5; tactic =>
      rename_i count
      have shift : count = 3 := rfl
      simp only [shift, show 3 < 64 by decide, show (3 == (0 : Nat)) = false by decide,
        show (3 == (1 : Nat)) = false by decide, Bool.false_eq_true, ite_true, ite_false]
      intro af oflag
      sym => kstep 4; tactic =>
      refine .done _ ⟨rfl, rfl, $fr, $hr, $hk, $hi, ?_⟩
      simp (config := { zetaDelta := true }) [($hk), answer, Example.rows, hi1]
      exact rotate $k
    simp only [show (b == BitVec.zero 64) = false by
      simp (config := { zetaDelta := true }) [BitVec.zero, ($hi), BitVec.sub_eq_iff_eq_add]
      exact hi1, Bool.false_eq_true, ite_false]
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
  runDispatch k i hk hi fr hr

theorem faultProvider [WellFormedLayout (prog faultCode)] (orig : MachineData) :
    Provider (driver faultCode orig) Example.keys Example.faultRows := by
  rintro k _ v i m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi⟩
  dsimp only at hpc hm hk hi
  subst pc m
  dsimp only [driver]
  sym => kstep 4; tactic =>
  rename_i a _
  by_cases bad : k &&& 24 = 24
  · simp only [show (a == BitVec.zero 64) = true by
      simp (config := { zetaDelta := true }) [BitVec.zero, hk, BitVec.sub_eq_iff_eq_add]
      exact bad, Bool.not_true, Bool.false_eq_true, ite_false]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, Example.faultRows]
    rw [ite_eq_left (show k &&& 24#64 = 24#64 from bad)]
  simp only [show (a == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk, BitVec.sub_eq_iff_eq_add]
    exact bad, Bool.not_false, ite_true]
  rw [show answer Example.faultRows k i = answer Example.rows k i by
    simp only [answer, Example.faultRows, beq_iff_eq, ite_eq_right bad]]
  runDispatch k i hk hi fr hr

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

end GenericLace.Native.X64

#print axioms GenericLace.Native.X64.exampleCorrect
#print axioms GenericLace.Native.X64.emptyCorrect
#print axioms GenericLace.Native.X64.faultCorrect
