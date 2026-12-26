import Common
import KernelArm64
import Kraken.Tactics

open GenericLace.Native.Arm64

namespace Submission

theorem edge_provider : GenericLasso.Packed.Arm64.EdgeProvider edges := by
  letI := LaceImage.layout
  rintro orig v k i x j m ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi, hx, hj⟩
  dsimp only at hpc hm hk hi hx hj
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  have past : (a != 0) = true ↔ j ≠ 0 := by
    simp (config := { zetaDelta := true }) [hj]
  simp only [past]
  split
  · rename_i later
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    rw [edges, ite_eq_left later]
    rfl
  rename_i first
  rw [edges, ite_eq_right first]
  sym => kstep 3; tactic =>
  rename_i b
  have blocked : (b == 0) = true ↔ x &&& 24 = 24 := by
    simp (config := { zetaDelta := true }) [hx]
  simp only [blocked]
  split
  · sym => kstep 2; tactic =>
    exact .done _ ⟨rfl, rfl, fr, hr, hk, hi, rfl⟩
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [hx]

end Submission
