import Common
import KernelArm64
import Kraken.Tactics

open GenericLace.Native.Arm64

namespace Submission

#guard_msgs (drop info) in
theorem edge_provider : GenericLasso.Packed.Arm64.EdgeProvider edges := by
  letI := LaceImage.layout
  rintro orig v k i x j m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi, hx, hj⟩
  dsimp only at hpc hm hk hi hx hj
  subst pc m
  dsimp only [driver]
  sym => kstep 2; tactic =>
  rename_i a
  have blocked : (a != 0) = true ↔ x &&& 8#64 ≠ 0#64 := by
    simp (config := { zetaDelta := true }) [hx]
  simp only [blocked]
  split
  · rename_i stop
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, stop]
  rename_i enabled
  simp at enabled
  sym => kstep 1; tactic =>
  rename_i b
  have toggle : (b == 0) = true ↔ j = 0#64 := by
    simp (config := { zetaDelta := true }) [hj]
  simp only [toggle]
  split
  · rename_i first
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, enabled, first, hx]
  rename_i later
  sym => kstep 2; tactic =>
  rename_i c
  have idle : (c == 0) = true ↔ j = 1#64 := by
    simp (config := { zetaDelta := true }) [hj, BitVec.sub_eq_iff_eq_add]
  simp only [idle]
  split
  · rename_i second
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, enabled, second, hx]
  rename_i past
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [edges, enabled, later, past]

end Submission
