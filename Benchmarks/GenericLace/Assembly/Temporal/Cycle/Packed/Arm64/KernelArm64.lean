module

public import Packed
public import LaceImage
public import CallArm64
import Kraken.Tactics

@[expose] public section

namespace GenericLasso.Packed.Arm64

open GenericLace.Native GenericLace.Native.Arm64 Kraken.AArch64
attribute [local instance] LaceImage.layout

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The model computes one edge from the current product vertex and cursor.
The original search key and child cursor stay live across the call. -/
def request (orig : MachineData) (v : V) (k i x j : W) (m : Mem 64) (s : MachineState) : Prop :=
  s.pc = (prog LaceImage.code).toExecutable.addrOf 79 ∧
  s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
  s.data.regs.X5.toBitVec = k ∧ s.data.regs.X6.toBitVec = i ∧
  s.data.regs.X7.toBitVec = x ∧ s.data.regs.X8.toBitVec = j

def reply (orig : MachineData) (v : V) (k i e : W) (m : Mem 64) (s : MachineState) : Prop :=
  s.pc = (prog LaceImage.code).toExecutable.addrOf 63 ∧
  s.data.dmem = m ∧ frame orig s.data ∧ regs v s.data ∧
  s.data.regs.X5.toBitVec = k ∧ s.data.regs.X6.toBitVec = i ∧ s.data.regs.X7.toBitVec = e

def EdgeProvider (edges : Edges) : Prop :=
  ∀ orig v k i x j m s, request orig v k i x j m s →
    Eventually (driver LaceImage.code orig).step (reply orig v k i (edges x j) m) s

private theorem tracked (k : W) : k >>> 15 ≠ 0 ↔ saved k ≠ 0 := by
  simp [saved, ← BitVec.toNat_inj, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem resume {orig v k i e m s} (hs : reply orig v k i e m s) :
    Eventually (driver LaceImage.code orig).step
      ((driver LaceImage.code orig).accept v k i (update k i e) m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hr, hk, hi, he⟩
  dsimp only at hpc hm hk hi he
  subst pc m
  dsimp only [driver]
  sym => kstep 1; tactic =>
  rename_i a
  have empty : (a == 0) = true ↔ e = 0 := by
    simp (config := { zetaDelta := true }) [he]
  simp only [empty]
  split
  · rename_i last
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [he, update, last]
  rename_i more
  simp at more
  sym => kstep 2; tactic =>
  rename_i b
  have track : (b != 0) = true ↔ saved k ≠ 0 := by
    simp (config := { zetaDelta := true }) [hk]
    exact tracked k
  simp only [track]
  split
  · rename_i tracking
    simp at tracking
    sym => kstep 4; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [hk, he, update, more, tracking]
  rename_i before
  simp at before
  sym => kstep 2; tactic =>
  rename_i c
  have start : (c != 0) = true ↔ i &&& 1 ≠ 0 := by
    simp (config := { zetaDelta := true }) [hi]
  simp only [start]
  split
  · rename_i save
    simp at save
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
    simp (config := { zetaDelta := true }) [hk, he, update, more, before, save, BitVec.or_comm]
  rename_i skip
  simp at skip
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_⟩
  simp (config := { zetaDelta := true }) [current, he, update, more, before, skip]

private theorem dispatch {orig v k i m s} (hs : (driver LaceImage.code orig).ask v k i m s)
    (openCycle : saved k ≠ current k) :
    Eventually (driver LaceImage.code orig).step
      (request orig v k i (current k) (cursor k i) m) s := by
  rcases s with ⟨t, pc⟩
  rcases hs with ⟨hpc, hm, fr, hr, hk, hi⟩
  dsimp only at hpc hm hk hi
  subst pc m
  dsimp only [driver]
  sym => kstep 4; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by
    simp (config := { zetaDelta := true }) [hk]
    exact Ne.symm openCycle)]
  sym => kstep 2; tactic =>
  rename_i b
  have track : (b != 0) = true ↔ saved k ≠ 0 := by
    simp (config := { zetaDelta := true }) [hk]
    exact tracked k
  simp only [track]
  split
  · rename_i tracking
    simp at tracking
    refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_, ?_⟩
    all_goals simp (config := { zetaDelta := true }) [hk, hi, current, cursor, tracking]
  rename_i before
  simp at before
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, rfl, fr, hr, hk, hi, ?_, ?_⟩
  all_goals simp (config := { zetaDelta := true }) [hk, hi, current, cursor, before]

/-- Compose the checked monitor with arbitrary product code in this ELF. -/
theorem provider {edges : Edges} {keys : List W} {rows : Rows}
    (h : EdgeProvider edges) (agrees : ∀ k ∈ keys, ∀ i, query edges k i = answer rows k i) :
    letI := LaceImage.layout
    ∀ orig, Provider (driver LaceImage.code orig) keys rows := by
  letI := LaceImage.layout
  intro orig k key v i m s hs
  rw [← agrees k key i, query]
  split
  · rename_i closed
    rcases s with ⟨t, pc⟩
    rcases hs with ⟨hpc, hm, fr, hr, hk, hi⟩
    dsimp only at hpc hm hk hi
    subst pc m
    dsimp only [driver]
    sym => kstep 4; tactic =>
    rename_i a
    rw [ite_eq_left (show (a == 0) = true by
      simp (config := { zetaDelta := true }) [hk]
      exact Eq.symm closed)]
    sym => kstep 2; tactic =>
    exact .done _ ⟨rfl, rfl, fr, hr, hk, hi, rfl⟩
  rename_i openCycle
  refine eventually_trans _ _ _ _ (dispatch hs openCycle) ?_
  intro t req
  exact eventually_trans _ _ _ _ (h _ _ _ _ _ _ _ _ req) (fun _ => resume)

end GenericLasso.Packed.Arm64
