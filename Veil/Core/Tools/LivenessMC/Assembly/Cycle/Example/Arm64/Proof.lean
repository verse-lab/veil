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
  -- A closed cycle takes precedence over all row and cursor tests.
  sym => kstep 2; tactic =>
  rename_i a
  have closed : (a != 0) = true ↔ k &&& 128#64 ≠ 0#64 := by
    simp (config := { zetaDelta := true }) [hk]
  simp only [closed]
  split
  · rename_i bad
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, bad]
  rename_i good
  simp at good
  -- A blocked property gate terminates the row.
  sym => kstep 3; tactic =>
  rename_i b
  have blocked : (b == 0) = true ↔ k &&& 48#64 = 48#64 := by
    simp (config := { zetaDelta := true }) [hk]
  simp only [blocked]
  split
  · rename_i stop
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, good, stop]
  rename_i expand
  -- Toggle the phase, then test whether the current edge is tracked.
  sym => kstep 3; tactic =>
  rename_i c
  have tracking : (c != 0) = true ↔ k &&& 64#64 ≠ 0#64 := by
    simp (config := { zetaDelta := true }) [hk]
  simp only [tracking]
  split
  · rename_i tracked
    sym => kstep 1; tactic =>
    rename_i d
    have later : (d != 0) = true ↔ i ≠ 0 := by
      simp (config := { zetaDelta := true }) [hi]
    simp only [later]
    split
    · rename_i nonzero
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
      have large : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun eq => nonzero (BitVec.eq_of_toNat_eq eq)
      simp (config := { zetaDelta := true }) [answer, rows, good, expand, tracked]
      rw [List.getElem?_eq_none large]
      rfl
    rename_i first
    simp at first
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [hk, answer, rows, good, expand, tracked, first]
  -- Cursor zero stays untracked. Cursor one starts tracking.
  rename_i untracked
  simp at untracked
  sym => kstep 1; tactic =>
  rename_i d
  have zero : (d == 0) = true ↔ i = 0 := by
    simp (config := { zetaDelta := true }) [hi]
  simp only [zero]
  split
  · rename_i first
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [hk, answer, rows, good, expand, untracked, first]
  rename_i nonzero
  sym => kstep 2; tactic =>
  rename_i e
  have past : (e != 0) = true ↔ i ≠ 1 := by
    simp (config := { zetaDelta := true }) [hi, BitVec.sub_eq_iff_eq_add]
  simp only [past]
  split
  · rename_i notSecond
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    have large : 2 ≤ i.toNat := by
      have h₀ : i.toNat ≠ 0 := fun eq => nonzero (BitVec.eq_of_toNat_eq eq)
      have h₁ : i.toNat ≠ 1 := fun eq => notSecond (BitVec.eq_of_toNat_eq eq)
      omega
    simp (config := { zetaDelta := true }) [answer, rows, good, expand, untracked]
    rw [List.getElem?_eq_none large]
    rfl
  rename_i second
  simp at second
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [hk, answer, rows, good, expand, untracked, second]

end Submission
