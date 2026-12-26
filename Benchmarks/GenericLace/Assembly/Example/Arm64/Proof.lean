import Common
import LaceImage
import CallArm64
import Kraken.Tactics

open GenericLace.Native GenericLace.Native.Arm64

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
  rename_i flag
  by_cases bad : k = 16#64
  · rw [ite_eq_right (show ¬(flag != 0) = true by
      simp (config := { zetaDelta := true }) [hk, bad])]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, bad]
  rw [ite_eq_left (show (flag != 0) = true by
    simp (config := { zetaDelta := true }) [hk]; exact bad)]
  -- Only cursor zero returns a successor.
  sym => kstep 1; tactic =>
  rename_i a
  by_cases first : i = 0
  · rw [ite_eq_left (show (a == 0) = true by simp (config := { zetaDelta := true }) [hi, first])]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [hk, answer, rows, bad, first]
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hi]; exact first)]
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  have large : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun eq => first (BitVec.eq_of_toNat_eq eq)
  simp (config := { zetaDelta := true }) [answer, rows, bad]
  rw [List.getElem?_eq_none large]
  rfl

end Submission
