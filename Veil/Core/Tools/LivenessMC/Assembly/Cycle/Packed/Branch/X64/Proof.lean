import Common
import KernelX64
import Kraken.Tactics

namespace Submission

open GenericLasso.Packed.X64
attribute [local instance] LaceImage.layout

#guard_msgs (drop info) in
set_option maxHeartbeats 1000000 in
theorem edge_provider : EdgeProvider edges := by
  rintro orig v k i x j m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi, hx, hj⟩
  dsimp only at hpc hm hk hi hx hj
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  have toggle : (a == BitVec.zero 64) = true ↔ j = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hj]
  simp only [toggle]
  split
  · rename_i first
    sym => kstep 3; tactic =>
    rename_i b _
    have blocked : (!(b == BitVec.zero 64)) = true ↔ x &&& 8#64 ≠ 0#64 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, hx]
    simp only [blocked]
    split
    · rename_i stop
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
      simp (config := { zetaDelta := true }) [edges, stop]
    rename_i enabled
    simp at enabled
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, first, enabled, hx]
  rename_i later
  sym => kstep 2; tactic =>
  rename_i c _
  have past : (!(c == BitVec.zero 64)) = true ↔ j ≠ 1#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hj, BitVec.sub_eq_iff_eq_add]
  simp only [past]
  split
  · rename_i stop
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, later, stop]
  rename_i second
  simp at second
  sym => kstep 3; tactic =>
  rename_i d _
  have enabled : (d == BitVec.zero 64) = true ↔ x &&& 8#64 = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hx]
  simp only [enabled]
  split
  · rename_i idle
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, second, idle, hx]
  rename_i stop
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [edges, stop]

end Submission
