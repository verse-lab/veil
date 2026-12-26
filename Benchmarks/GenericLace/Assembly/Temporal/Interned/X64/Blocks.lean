module

public import EndToEnd
public import DfsImage
import Kraken.Tactics
import Kraken.X64.Sep

@[expose] public section

namespace GenericLasso.Interned.X64

open Std.ExtHashMap Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
attribute [local instance] DfsImage.layout

variable (ctx : BitVec 64) (before : MachineData) (ra : Int64) (R : Mem 64 → Prop)

abbrev regs (t : MachineData) (r : UInt64) :=
  SysV.Call 0 R ra t ∧ t.regs.rsp = before.regs.rsp ∧ SavedRegs before t ∧
  t.regs.rdi.toBitVec = ctx ∧ t.regs.rsi.toBitVec = r.toBitVec

/-- The handler is immediately after the checked bytes. The external
bridge resumes at the internal label with RAX holding its reply. -/
theorem locations :
    DfsImage.code[0]? = some (.label "lasso_dfs") ∧
    DfsImage.code[13]? = some (.label "dfs_resume") ∧
    DfsImage.code[50]? = some (.label "dfs_handler") ∧
    DfsImage.code.length = 51 := by decide +kernel

def kernel : Kernel MachineState where
  step := step1 DfsImage.code.toExecutable
  entry r s := s.pc = DfsImage.code.toExecutable.addrOf 0 ∧ regs ctx before ra R s.data r
  ask r s := s.pc = DfsImage.code.toExecutable.addrOf 50 ∧ regs ctx before ra R s.data r
  resume r a s := s.pc = DfsImage.code.toExecutable.addrOf 13 ∧ regs ctx before ra R s.data r ∧
    s.data.regs.rax.toBitVec = a.toBitVec
  exit x s := s.pc = ra ∧ SysV.Ret 0 R ra before s.data ∧ s.data.regs.rax.toBitVec = x.toBitVec

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem entry (t : MachineData) (req : UInt64) (call : SysV.Call 0 R ra t)
    (arg : t.regs.rdi.toBitVec = ctx) (r : t.regs.rsi.toBitVec = req.toBitVec) :
    (kernel ctx t ra R).entry req ⟨t, DfsImage.code.toExecutable.addrOf 0⟩ :=
  ⟨rfl, call, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, arg, r⟩

#guard_msgs (drop info) in
private theorem finish (r v : UInt64) (hv : (r = 5 ∧ v = 0) ∨ (r = 6 ∧ v = 1)) :
    ∀ t, (kernel ctx before ra R).entry r t →
      Eventually (kernel ctx before ra R).step ((kernel ctx before ra R).exit v) t := by
  rintro ⟨t, pc⟩ ⟨hpc, ⟨_, hdf, hm⟩, sp, saved, arg, hr⟩
  dsimp only at hpc hr sp
  subst pc
  dsimp only [kernel]
  sym => kstep 2; tactic =>
  rename_i a _
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  case inl =>
    simp only [show (a == BitVec.zero 64) = true by
      simp (config := { zetaDelta := true }) [BitVec.zero, hr], ite_true]
    sym => kstep 2; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, saved, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [sp]
    · rw [← sp]
      exact Owned.intro hm (Int.toBytes_length _ _)
  case inr =>
    simp only [show (a == BitVec.zero 64) = false by
      simp (config := { zetaDelta := true }) [BitVec.zero, hr], Bool.false_eq_true, ite_false]
    sym => kstep 2; tactic =>
    rename_i b _
    simp only [show (b == BitVec.zero 64) = true by
      simp (config := { zetaDelta := true }) [BitVec.zero, hr], ite_true]
    sym => kstep 2; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, saved, ?_⟩, rfl⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [sp]
    · rw [← sp]
      exact Owned.intro hm (Int.toBytes_length _ _)

#guard_msgs (drop info) in
private theorem ask : ∀ r t, r ≠ 5 → r ≠ 6 → (kernel ctx before ra R).entry r t →
    Eventually (kernel ctx before ra R).step ((kernel ctx before ra R).ask r) t := by
  rintro r ⟨t, pc⟩ n5 n6 ⟨hpc, call, sp, saved, arg, hr⟩
  dsimp only at hpc hr
  subst pc
  dsimp only [kernel]
  sym => kstep 2; tactic =>
  rename_i a _
  simp only [show (a == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, hr, BitVec.sub_eq_iff_eq_add]
    exact n5 ∘ UInt64.toBitVec_inj.mp, Bool.false_eq_true, ite_false]
  sym => kstep 2; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, hr, BitVec.sub_eq_iff_eq_add]
    exact n6 ∘ UInt64.toBitVec_inj.mp, Bool.false_eq_true, ite_false]
  sym => kstep 1; tactic =>
  exact .done _ ⟨rfl, call, sp, saved, arg, hr⟩


#guard_msgs (drop info) in
private theorem next : ∀ r a t, (kernel ctx before ra R).resume r a t →
    Eventually (kernel ctx before ra R).step
      ((kernel ctx before ra R).entry (dispatch r a)) t := by
  rintro r a ⟨t, pc⟩ ⟨hpc, ⟨call, sp, saved, arg, hr⟩, ha⟩
  dsimp only at hpc hr ha
  subst pc
  dsimp only [kernel]
  sym => kstep 2; tactic =>
  rename_i fr0 _
  have eqr0 : (fr0 == BitVec.zero 64) = true ↔ r = 0 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hr]
    exact UInt64.toBitVec_inj
  simp only [eqr0]
  split
  · sym => kstep 2; tactic =>
    rename_i fa0 _
    have eqa0 : (fa0 == BitVec.zero 64) = true ↔ a = 0 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, ha]
      exact UInt64.toBitVec_inj
    simp only [eqa0]
    split
    · sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
      simp (config := { zetaDelta := true }) [dispatch, *]
    sym => kstep 2; tactic =>
    rename_i fa1 _
    have eqa1 : (fa1 == BitVec.zero 64) = true ↔ a = 1 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, ha, BitVec.sub_eq_iff_eq_add]
      exact UInt64.toBitVec_inj
    simp only [eqa1]
    split
    · sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
      simp (config := { zetaDelta := true }) [dispatch, *]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
    simp (config := { zetaDelta := true }) [dispatch, *]
  sym => kstep 2; tactic =>
  rename_i fr1 _
  have eqr1 : (fr1 == BitVec.zero 64) = true ↔ r = 1 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hr, BitVec.sub_eq_iff_eq_add]
    exact UInt64.toBitVec_inj
  simp only [eqr1]
  split
  · sym => kstep 2; tactic =>
    rename_i fa0 _
    have eqa0 : (fa0 == BitVec.zero 64) = true ↔ a = 0 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, ha]
      exact UInt64.toBitVec_inj
    simp only [eqa0]
    split
    · sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
      simp (config := { zetaDelta := true }) [dispatch, *]
    sym => kstep 2; tactic =>
    rename_i fa1 _
    have eqa1 : (fa1 == BitVec.zero 64) = true ↔ a = 1 := by
      simp (config := { zetaDelta := true }) [BitVec.zero, ha, BitVec.sub_eq_iff_eq_add]
      exact UInt64.toBitVec_inj
    simp only [eqa1]
    split
    · sym => kstep 2; tactic =>
      refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
      simp (config := { zetaDelta := true }) [dispatch, *]
    sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
    simp (config := { zetaDelta := true }) [dispatch, *]
  sym => kstep 2; tactic =>
  rename_i fr3 _
  have eqr3 : (fr3 == BitVec.zero 64) = true ↔ r = 3 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hr, BitVec.sub_eq_iff_eq_add]
    exact UInt64.toBitVec_inj
  simp only [eqr3]
  split
  · sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
    simp (config := { zetaDelta := true }) [dispatch, *]
  sym => kstep 2; tactic =>
  rename_i fa0 _
  have eqa0 : (fa0 == BitVec.zero 64) = true ↔ a = 0 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, ha]
    exact UInt64.toBitVec_inj
  simp only [eqa0]
  split
  · sym => kstep 2; tactic =>
    refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
    simp (config := { zetaDelta := true }) [dispatch, *]
  sym => kstep 2; tactic =>
  refine .done _ ⟨rfl, call, sp, saved, arg, ?_⟩
  simp (config := { zetaDelta := true }) [dispatch, *]

theorem blocks : Blocks (kernel ctx before ra R) where
  empty := finish ctx before ra R 5 0 (.inl ⟨rfl, rfl⟩)
  found := finish ctx before ra R 6 1 (.inr ⟨rfl, rfl⟩)
  request := ask ctx before ra R
  next := next ctx before ra R

end GenericLasso.Interned.X64

namespace GenericLasso.Interned.X64
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack Std.ExtHashMap

/-- Both entry points admit calls for every request and reply. -/
theorem callable (ctx : BitVec 64) (ra : Int64) (r a : UInt64) :
    ∃ before t, (kernel ctx before ra emp).entry r t ∧
      ∃ u, (kernel ctx before ra emp).resume r a u := by
  let t : MachineData := {
    regs := { rsp := 0x10008, rdi := .ofBitVec ctx, rsi := r, rax := a }
    dmem := (Int.toBytes 8 ra.toBitVec.toInt).At 0x10008 }
  have call : SysV.Call 0 emp ra t := by
    refine ⟨?_, rfl, ?_⟩
    · exact show (0x10008 : Nat) % 16 = 8 by decide
    · simp only [Owned.zero, sep_emp]
      rfl
  letI := DfsImage.layout
  refine ⟨t, _, entry ctx ra _ t r call rfl rfl, ⟨t, DfsImage.code.toExecutable.addrOf 13⟩,
    rfl, ⟨call, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩

end GenericLasso.Interned.X64

namespace GenericLasso.Interned.X64
open Std.ExtHashMap
open Kraken.X64

def segments (f : BitVec 64 × MachineData × Int64 × (Mem 64 → Prop)) : Kernel MachineState :=
  kernel f.1 f.2.1 f.2.2.1 f.2.2.2

theorem verified : ∀ f, Blocks (segments f) :=
  fun _ => blocks _ _ _ _

def CallableLoop : Prop :=
  (∀ ctx ra r a, ∃ before t, (kernel ctx before ra emp).entry r t ∧
    ∃ u, (kernel ctx before ra emp).resume r a u)

theorem loop_callable : CallableLoop := callable

end GenericLasso.Interned.X64
