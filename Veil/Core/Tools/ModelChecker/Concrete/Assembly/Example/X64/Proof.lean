import Common
import LaceImage
import CallX64
import Kraken.Tactics

open GenericLace.Native GenericLace.Native.X64

namespace Submission

set_option maxHeartbeats 1000000 in
theorem provider :
    letI := LaceImage.layout
    ∀ t, Provider (driver LaceImage.code t) keys rows := by
  letI := LaceImage.layout
  rintro orig k _ v i m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi⟩
  dsimp only at hpc hm hk hi
  subst pc m
  dsimp only [driver]
  -- Test the invariant at the current key.
  sym => kstep 2; tactic =>
  rename_i a _
  by_cases bad : k = 16#64
  · simp only [show (a == BitVec.zero 64) = true by
      simp (config := { zetaDelta := true }) [BitVec.zero, hk, bad],
      Bool.not_true, Bool.false_eq_true, ite_false]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, bad]
  simp only [show (a == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk, BitVec.sub_eq_iff_eq_add]
    exact bad, Bool.not_false, ite_true]
  -- Only cursor zero returns a successor.
  sym => kstep 2; tactic =>
  rename_i b _
  by_cases first : i = 0
  · simp only [show (b == BitVec.zero 64) = true by
      simp (config := { zetaDelta := true }) [BitVec.zero, hi, first], ite_true]
    sym => kstep 3; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [hk, answer, rows, bad, first]
  simp only [show (b == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi]
    exact first, Bool.false_eq_true, ite_false]
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  have large : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun eq => first (BitVec.eq_of_toNat_eq eq)
  simp (config := { zetaDelta := true }) [answer, rows, bad]
  rw [List.getElem?_eq_none large]
  rfl

end Submission
