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
  have later : (!(a == BitVec.zero 64)) = true ↔ j ≠ 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hj]
  simp only [later]
  split
  · rename_i past
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, past]
  rename_i first
  simp at first
  sym => kstep 4; tactic =>
  rename_i b _
  have gate : (b == BitVec.zero 64) = true ↔ x &&& 24#64 = 24#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hx, BitVec.sub_eq_iff_eq_add]
  simp only [gate]
  split
  · rename_i blocked
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [edges, first, blocked]
  rename_i enabled
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [edges, first, enabled, hx]

end Submission
