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
  -- A closed cycle reports a violation for every cursor.
  sym => kstep 3; tactic =>
  rename_i a _
  have openCycle : (a == BitVec.zero 64) = true ↔ k &&& 128#64 = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk]
  simp only [openCycle]
  split
  case isFalse closed =>
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, closed]
  rename_i notClosed
  -- Check that the product allows this edge.
  sym => kstep 4; tactic =>
  rename_i b _
  have gate : (b == BitVec.zero 64) = true ↔ k &&& 48#64 = 48#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk, BitVec.sub_eq_iff_eq_add]
  simp only [gate]
  split
  · rename_i blocked
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, notClosed, blocked]
  rename_i enabled
  -- Toggle the phase, then test the tracking bit.
  sym => kstep 5; tactic =>
  rename_i c _
  have prefixMode : (c == BitVec.zero 64) = true ↔ k &&& 64#64 = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk]
  simp only [prefixMode]
  split
  · rename_i notTracking
    sym => kstep 2; tactic =>
    rename_i d _
    have zero : (d == BitVec.zero 64) = true ↔ i = 0 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, hi]
    simp only [zero]
    split
    · rename_i first
      sym => kstep 1; tactic =>
      refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
      simp (config := { zetaDelta := true }) [answer, rows, notClosed, enabled, notTracking, first, hk]
    rename_i later
    sym => kstep 2; tactic =>
    rename_i e _
    have notOne : (!(e == BitVec.zero 64)) = true ↔ i ≠ 1 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, hi, BitVec.sub_eq_iff_eq_add]
    simp only [notOne]
    split
    · rename_i past
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
      have large : 2 ≤ i.toNat := by
        have h0 : i.toNat ≠ 0 := fun h => later (BitVec.eq_of_toNat_eq h)
        have h1 : i.toNat ≠ 1 := fun h => past (BitVec.eq_of_toNat_eq h)
        omega
      simp (config := { zetaDelta := true }) [answer, rows, notClosed, enabled, notTracking]
      rw [List.getElem?_eq_none large]
      rfl
    rename_i second
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [answer, rows, notClosed, enabled, notTracking,
      show i = 1 by simpa using second, hk, BitVec.add_comm]
  rename_i tracking
  sym => kstep 2; tactic =>
  rename_i d _
  have nonzero : (!(d == BitVec.zero 64)) = true ↔ i ≠ 0 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi]
  simp only [nonzero]
  split
  · rename_i later
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    have large : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun eq => later (BitVec.eq_of_toNat_eq eq)
    simp (config := { zetaDelta := true }) [answer, rows, notClosed, enabled, tracking]
    rw [List.getElem?_eq_none large]
    rfl
  rename_i first
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [answer, rows, notClosed, enabled, tracking,
    show i = 0 by simpa using first, hk, BitVec.add_comm]

end Submission
