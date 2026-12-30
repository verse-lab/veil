module

public import Packed
public import LaceImage
public import CallX64
import Kraken.Tactics

@[expose] public section

namespace GenericLasso.Packed.X64

open GenericLace.Native GenericLace.Native.X64 Kraken.X64
attribute [local instance] LaceImage.layout

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem locations :
    (prog LaceImage.code)[97]? = some (.label "lasso_edge") ∧
    (prog LaceImage.code)[73]? = some (.label "lasso_resume") := by decide +kernel

abbrev enter (orig : MachineData) (v : V) (k i x j : W) (m : Mem 64) (s : MachineState) :=
  s.pc = (prog LaceImage.code).toExecutable.addrOf 97 ∧
  s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
  s.data.regs.r9.toBitVec = k ∧ s.data.regs.r10.toBitVec = i ∧
  s.data.regs.rax.toBitVec = x ∧ s.data.regs.r11.toBitVec = j

abbrev resume (orig : MachineData) (v : V) (k i e : W) (m : Mem 64) (s : MachineState) :=
  s.pc = (prog LaceImage.code).toExecutable.addrOf 73 ∧
  s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
  s.data.regs.r9.toBitVec = k ∧ s.data.regs.r10.toBitVec = i ∧
  s.data.regs.rax.toBitVec = e

/-- Only the outgoing product edge depends on the model. The plug-in
receives a vertex in RAX and a zero-based edge index in R11. -/
def EdgeProvider (edges : Edges) : Prop :=
  ∀ orig v k i x j m s, enter orig v k i x j m s →
    Eventually (step1 (prog LaceImage.code).toExecutable) (resume orig v k i (edges x j) m) s

-- For shifts by more than one, neither AF nor OF is specified.
local macro "shiftFlags " n:num : tactic =>
  `(tactic| (
    rename_i count
    have shift : count = $n := rfl
    simp only [shift, show $n < 64 by decide, show ($n == (0 : Nat)) = false by decide,
      show ($n == (1 : Nat)) = false by decide, Bool.false_eq_true, ite_true, ite_false]
    intro af oflag
  ))

#guard_msgs (drop info) in
private theorem next (orig : MachineData) (v : V) (k i e : W) (m : Mem 64) :
    ∀ s, resume orig v k i e m s →
      Eventually (step1 (prog LaceImage.code).toExecutable)
        ((driver LaceImage.code orig).accept v k i (update k i e) m) s := by
  rintro ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi, he⟩
  dsimp only at hpc hm hk hi he
  subst pc m
  sym => kstep 2; tactic =>
  rename_i a _
  have done : (a == BitVec.zero 64) = true ↔ e = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, he]
  simp only [done]
  split
  · rename_i last
    sym => kstep 1; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [update, he, last]
  rename_i more
  sym => kstep 2; tactic =>
  shiftFlags 15
  sym => kstep 1; tactic =>
  shiftFlags 3
  sym => kstep 1; tactic =>
  have track :
      (!(BitVec.ofNat 64 (BitVec.ofNat 64 (t.regs.r9.toBitVec.ushiftRight 15).toNat).toNat <<< 3 ==
        BitVec.zero 64)) = true ↔ saved k ≠ 0#64 := by
    have shr : BitVec.ofNat 64 ((k.toNat >>> 15) % 2^64) = k >>> 15 := by
      apply BitVec.eq_of_toNat_eq
      simp
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) k.isLt
    simp (config := { zetaDelta := true }) [BitVec.zero, hk, saved]
    rw [shr]
  simp only [track]
  split
  · rename_i tracking
    sym => kstep 5; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [update, he, more, tracking, hk, BitVec.and_comm, BitVec.or_comm]
  rename_i stem
  simp at stem
  sym => kstep 3; tactic =>
  rename_i c _
  have skip : (c == BitVec.zero 64) = true ↔ i &&& 1#64 = 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hi]
  simp only [skip]
  split
  · rename_i even
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [update, he, more, stem, even, current]
  rename_i odd
  sym => kstep 2; tactic =>
  shiftFlags 12
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [update, he, more, stem, odd, hk, BitVec.or_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

private theorem normalize (k : W) :
    BitVec.ofNat 64 (((k.toNat >>> 15) % 2^64) <<< 3 % 2^64) = saved k := by
  apply BitVec.eq_of_toNat_eq
  simp [saved, Nat.mod_eq_of_lt (show k.toNat >>> 15 < 2^64 from
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) k.isLt)]

#guard_msgs (drop info) in
private theorem execute {edges : Edges} (h : EdgeProvider edges)
    (orig : MachineData) (v : V) (k i : W) (m : Mem 64) :
    ∀ s, (driver LaceImage.code orig).ask v k i m s →
      Eventually (step1 (prog LaceImage.code).toExecutable)
        ((driver LaceImage.code orig).accept v k i (query edges k i) m) s := by
  rintro ⟨t, pc⟩ ⟨hpc, hm, fr, hr, hk, hi⟩
  dsimp only at hpc hm hk hi
  subst pc m
  sym => kstep 4; tactic =>
  shiftFlags 15
  sym => kstep 1; tactic =>
  shiftFlags 3
  sym => kstep 2; tactic =>
  rename_i a _
  have closed : (a == BitVec.zero 64) = true ↔ saved k = current k := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk, current, BitVec.sub_eq_iff_eq_add]
    rw [normalize]
  simp only [closed]
  split
  · rename_i bad
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [query, bad]
  rename_i openCycle
  rw [query, ite_eq_right openCycle]
  refine eventually_trans _ (enter orig v k i (current k) (cursor k i) t.dmem) _ _ ?_
    (fun s input => eventually_trans _ _ _ _ (h _ _ _ _ _ _ _ _ input) (next _ _ _ _ _ _))
  sym => kstep 3; tactic =>
  rename_i b _
  have track : (!(b == BitVec.zero 64)) = true ↔ saved k ≠ 0#64 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk]
    rw [normalize]
  simp only [track]
  split
  · rename_i tracking
    sym => kstep 0; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_, ?_⟩
    all_goals simp (config := { zetaDelta := true }) [hk, hi, current, cursor, tracking]
  rename_i stem
  simp at stem
  sym => kstep 1; tactic =>
  rename_i count
  have shift : count = 1 := rfl
  simp only [shift, show 1 < 64 by decide, show (1 == (0 : Nat)) = false by decide,
    show (1 == (1 : Nat)) = true by decide, Bool.false_eq_true, ite_true, ite_false]
  intro af
  sym => kstep 1; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hk, hi, current, cursor, stem]

theorem provider {edges : Edges} {keys : List W} {rows : Rows} (h : EdgeProvider edges)
    (agrees : ∀ k ∈ keys, ∀ i, query edges k i = answer rows k i) :
    letI := LaceImage.layout
    ∀ orig, Provider (driver LaceImage.code orig) keys rows := by
  intro orig k mem v i m s input
  rw [← agrees k mem i]
  exact execute h orig v k i m s input

end GenericLasso.Packed.X64
