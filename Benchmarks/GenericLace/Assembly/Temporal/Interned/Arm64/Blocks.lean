module

public import EndToEnd
public import DfsImage
import Kraken.Tactics

/-!
The assembly owns the request loop. A branch to the last label hands
control to the external handler. Its reply enters at `dfs_resume`.
-/

@[expose] public section

namespace GenericLasso.Interned.Arm64

open Kraken.AArch64
attribute [local instance] DfsImage.layout

/-- The loop preserves the entire data memory, SP, LR and all AAPCS64
callee-saved general-purpose registers. -/
abbrev Saved (before t : MachineData) : Prop :=
  t.dmem = before.dmem ∧ t.regs.SP = before.regs.SP ∧ t.regs.X30 = before.regs.X30 ∧
  AAPCS64.SavedRegs before t

/-- Kraken's directive indices count zero-size labels. -/
theorem locations :
    DfsImage.code[0]? = some (.label "lasso_dfs") ∧
    DfsImage.code[11]? = some (.label "dfs_resume") ∧
    DfsImage.code[44]? = some (.label "dfs_handler") ∧
    DfsImage.code.length = 45 := by decide +kernel

def kernel (ctx : BitVec 64) (before : MachineData) : Kernel MachineState where
  step := step1 DfsImage.code.toExecutable
  entry r t := t.pc = DfsImage.code.toExecutable.addrOf 0 ∧ Saved before t.data ∧
    t.data.regs.X0.toBitVec = ctx ∧ t.data.regs.X1 = r
  ask r t := t.pc = DfsImage.code.toExecutable.addrOf 44 ∧ Saved before t.data ∧
    t.data.regs.X0.toBitVec = ctx ∧ t.data.regs.X1 = r
  resume r a t := t.pc = DfsImage.code.toExecutable.addrOf 11 ∧ Saved before t.data ∧
    t.data.regs.X0.toBitVec = ctx ∧ t.data.regs.X1 = r ∧ t.data.regs.X2 = a
  exit out t := t.pc = before.regs.X30.toInt64 ∧ Saved before t.data ∧ t.data.regs.X0 = out

theorem exists_entry (ctx : BitVec 64) (before : MachineData) (r : UInt64) :
    ∃ t, (kernel ctx before).entry r t := by
  let t := { before with regs := { before.regs with X0 := .ofBitVec ctx, X1 := r } }
  refine ⟨⟨t, DfsImage.code.toExecutable.addrOf 0⟩, rfl, ?_, rfl, rfl⟩
  simp [Saved, AAPCS64.SavedRegs, t]

theorem exists_resume (ctx : BitVec 64) (before : MachineData) (r a : UInt64) :
    ∃ t, (kernel ctx before).resume r a t := by
  let t := { before with regs := { before.regs with X0 := .ofBitVec ctx, X1 := r, X2 := a } }
  refine ⟨⟨t, DfsImage.code.toExecutable.addrOf 11⟩, rfl, ?_, rfl, rfl, rfl⟩
  simp [Saved, AAPCS64.SavedRegs, t]

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (ctx : BitVec 64) (before : MachineData)

private theorem empty (t : MachineState) (h : (kernel ctx before).entry 5 t) :
    Eventually (kernel ctx before).step ((kernel ctx before).exit 0) t := by
  rcases t with ⟨t, pc⟩
  obtain ⟨hpc, saved, _, hr⟩ := h
  dsimp only at hpc hr saved
  subst pc
  dsimp only [kernel]
  sym => kstep 2; tactic =>
  rename_i a
  rw [ite_eq_left (show (a == 0) = true by simp (config := { zetaDelta := true }) [hr])]
  sym => kstep 2; tactic =>
  refine .done _ ⟨?_, saved, rfl⟩
  apply Int64.toBitVec_inj.mp
  simp (config := { zetaDelta := true }) [saved.2.2.1]

private theorem found (t : MachineState) (h : (kernel ctx before).entry 6 t) :
    Eventually (kernel ctx before).step ((kernel ctx before).exit 1) t := by
  rcases t with ⟨t, pc⟩
  obtain ⟨hpc, saved, _, hr⟩ := h
  dsimp only at hpc hr saved
  subst pc
  dsimp only [kernel]
  sym => kstep 2; tactic =>
  rename_i a
  rw [ite_eq_right (show ¬(a == 0) = true by simp (config := { zetaDelta := true }) [hr])]
  sym => kstep 2; tactic =>
  rename_i b
  rw [ite_eq_right (show ¬(b != 0) = true by simp (config := { zetaDelta := true }) [hr])]
  sym => kstep 2; tactic =>
  refine .done _ ⟨?_, saved, rfl⟩
  apply Int64.toBitVec_inj.mp
  simp (config := { zetaDelta := true }) [saved.2.2.1]

private theorem request (r : UInt64) (t : MachineState) (h5 : r ≠ 5) (h6 : r ≠ 6)
    (h : (kernel ctx before).entry r t) :
    Eventually (kernel ctx before).step ((kernel ctx before).ask r) t := by
  rcases t with ⟨t, pc⟩
  obtain ⟨hpc, saved, hc, hr⟩ := h
  dsimp only at hpc hr
  subst pc
  dsimp only [kernel]
  sym => kstep 2; tactic =>
  rename_i a
  have stop : (a == 0) = true ↔ r = 5 := by
    rw [← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true }) [hr, BitVec.sub_eq_iff_eq_add]
  rw [ite_eq_right (mt stop.mp h5)]
  sym => kstep 2; tactic =>
  rename_i b
  have more : (b != 0) = true ↔ r ≠ 6 := by
    simp only [Ne, ← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true }) [hr, BitVec.sub_eq_iff_eq_add]
  rw [ite_eq_left (more.mpr h6)]
  exact .done _ ⟨rfl, saved, hc, hr⟩

private theorem resume (r a : UInt64) (t : MachineState) (h : (kernel ctx before).resume r a t) :
    Eventually (kernel ctx before).step ((kernel ctx before).entry (dispatch r a)) t := by
  rcases t with ⟨t, pc⟩
  obtain ⟨hpc, saved, hc, hr, ha⟩ := h
  dsimp only at hpc hr ha
  subst pc
  dsimp only [kernel]
  sym => kstep 1; tactic =>
  rename_i x
  have inspect : (x == 0) = true ↔ r = 0 := by
    rw [← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true }) [hr]
  simp only [inspect]
  split
  · sym => kstep 1; tactic =>
    rename_i u
    have zero : (u == 0) = true ↔ a = 0 := by
      rw [← UInt64.toBitVec_inj]
      simp (config := { zetaDelta := true }) [ha]
    simp only [zero]
    split
    · sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, saved, hc, ?_⟩
      simp [dispatch, *]
      rfl
    sym => kstep 2; tactic =>
    rename_i v
    have other : (v != 0) = true ↔ a ≠ 1 := by
      simp only [Ne, ← UInt64.toBitVec_inj]
      simp (config := { zetaDelta := true }) [ha, BitVec.sub_eq_iff_eq_add]
    simp only [other, Ne, ite_not]
    split
    all_goals
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, saved, hc, ?_⟩
      simp [dispatch, *]
      rfl
  sym => kstep 2; tactic =>
  rename_i y
  have readEdge : (y == 0) = true ↔ r = 1 := by
    rw [← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true }) [hr, BitVec.sub_eq_iff_eq_add]
  simp only [readEdge]
  split
  · sym => kstep 1; tactic =>
    rename_i u
    have zero : (u == 0) = true ↔ a = 0 := by
      rw [← UInt64.toBitVec_inj]
      simp (config := { zetaDelta := true }) [ha]
    simp only [zero]
    split
    · sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, saved, hc, ?_⟩
      simp [dispatch, *]
      rfl
    sym => kstep 2; tactic =>
    rename_i v
    have other : (v != 0) = true ↔ a ≠ 1 := by
      simp only [Ne, ← UInt64.toBitVec_inj]
      simp (config := { zetaDelta := true }) [ha, BitVec.sub_eq_iff_eq_add]
    simp only [other, Ne, ite_not]
    split
    all_goals
      sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, saved, hc, ?_⟩
      simp [dispatch, *]
      rfl
  -- Push ignores the reply. Update and pop inspect its zero flag.
  sym => kstep 2; tactic =>
  rename_i z
  have push : (z == 0) = true ↔ r = 3 := by
    rw [← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true }) [hr, BitVec.sub_eq_iff_eq_add]
  simp only [push]
  split
  · sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, saved, hc, ?_⟩
    simp [dispatch, *]
    rfl
  sym => kstep 1; tactic =>
  rename_i u
  have zero : (u == 0) = true ↔ a = 0 := by
    rw [← UInt64.toBitVec_inj]
    simp (config := { zetaDelta := true }) [ha]
  simp only [zero]
  split
  all_goals
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, saved, hc, ?_⟩
    simp [dispatch, *]
    rfl

theorem blocks : Blocks (kernel ctx before) :=
  ⟨empty ctx before, found ctx before, request ctx before, resume ctx before⟩

end GenericLasso.Interned.Arm64

namespace GenericLasso.Interned.Arm64

open Kraken.AArch64

def segments (f : BitVec 64 × MachineData) : Kernel MachineState :=
  kernel f.1 f.2

theorem verified : ∀ f, Blocks (segments f) :=
  fun _ => blocks _ _

def CallableLoop : Prop :=
  (∀ ctx before r, ∃ t, (kernel ctx before).entry r t) ∧
  (∀ ctx before r a, ∃ t, (kernel ctx before).resume r a t)

theorem loop_callable : CallableLoop := ⟨exists_entry, exists_resume⟩

end GenericLasso.Interned.Arm64
