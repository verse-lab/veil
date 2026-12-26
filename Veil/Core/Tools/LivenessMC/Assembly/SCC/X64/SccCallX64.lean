module

public import SccCall
public import KernelX64

@[expose] public section

namespace GenericLasso.Packed.X64

open GenericLace.Native GenericLace.Native.X64 GenericLasso.SCC
open Kraken.X64 Kraken.X64.Stack Std.ExtHashMap

attribute [local instance] LaceImage.layout

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A complete SysV call. Arguments are the table address, an encoded root,
and the counter carried over from previous roots. Both result words, the
entire table and the preserved caller frame are observed after ret. -/
def Returns (image : Program) [Kraken.WellFormedLayout image]
    (entry : "lasso_scc" ∈ Kraken.Program.labels image)
    (root count : W) (words : Array W) (out : SCC.Result) : Prop :=
  ∀ (base : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec image "lasso_scc" ra
      (fun t => SysV.Call 0 (wordsAt base words.toList ⋆ R) ra t ∧
        SysV.ArgU64 t base ∧ t.regs.rsi.toBitVec = root ∧ t.regs.rdx.toBitVec = count)
      (fun t u => SysV.Ret 0 (wordsAt base out.words.toList ⋆ R) ra t u ∧
        SysV.RetU64 u out.v ∧ u.regs.rdx.toBitVec = out.t) entry

/-- The extra region can contain a plug-in stack and mutable model state.
Its invariant may refer to the entry registers, including the stack pointer. -/
def ReturnsWithPrivate (I : MachineData → Mem 64 → Prop) (image : Program) [Kraken.WellFormedLayout image]
    (entry : "lasso_scc" ∈ Kraken.Program.labels image)
    (root count : W) (words : Array W) (out : SCC.Result) : Prop :=
  ∀ (base : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec image "lasso_scc" ra
      (fun t => SysV.Call 0 (wordsAt base words.toList ⋆ (R ⋆ I t)) ra t ∧
        SysV.ArgU64 t base ∧ t.regs.rsi.toBitVec = root ∧ t.regs.rdx.toBitVec = count)
      (fun t u => SysV.Ret 0 (wordsAt base out.words.toList ⋆ (R ⋆ I t)) ra t u ∧
        SysV.RetU64 u out.v ∧ u.regs.rdx.toBitVec = out.t) entry

variable {edges : Edges} {out : SCC.Result} {fuel : Nat} {root count : W} {words : Array W}

private theorem completeWithPrivate (I : MachineData → Mem 64 → Prop)
    (image : Program) [Kraken.WellFormedLayout image]
    {entry : "lasso_scc" ∈ Kraken.Program.labels image}
    (first : image.findIdx? (·.isLabel "lasso_scc") = some 0)
    (startPC : image.toExecutable.addrOf 0 = LaceImage.code.toExecutable.addrOf 0)
    (lift : ∀ {p s}, Eventually (step1 LaceImage.code.toExecutable) p s →
      Eventually (step1 image.toExecutable) p s)
    (impl : ∀ orig, Implements (cpuFor (step1 image.toExecutable) orig) edges program (I orig))
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out) :
    ReturnsWithPrivate I image entry root count words out := by
  intro base R ra
  erw [CallSpec, Kraken.CallSpec.eq_of_findIdx? first]
  rintro t ⟨⟨-, hdf, hmem⟩, hb, hv, ht⟩
  simp only [Owned.zero, emp_sep] at hmem
  rw [sep_comm_l, ← sep_assoc _ R (I t)] at hmem
  have start : (cpuFor (step1 image.toExecutable) t).atOp 0
      ⟨base, root, count, t.regs.rcx.toBitVec, t.regs.r8.toBitVec, t.regs.r9.toBitVec,
        t.regs.r10.toBitVec, t.regs.rax.toBitVec, t.regs.r11.toBitVec⟩
      t.dmem ⟨t, image.toExecutable.addrOf 0⟩ :=
    ⟨startPC, rfl, by simp [frame, SysV.SavedRegs], hb, hv, ht, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine eventually_trans _ _ _ _ ((impl t).callWithPrivate ok start hmem) ?_
  rintro s ⟨m, exit, memory⟩
  rw [sep_assoc _ R (I t), sep_comm_l] at memory
  exact lift (ret_correct exit hdf memory)

/-- Every successful abstract execution is realized by the linked binary,
for arbitrary legal input addresses and arbitrary caller-saved scratch values. -/
theorem verified_call (h : EdgeProvider edges)
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out) :
    Returns LaceImage.code (by exact .head _) root count words out := by
  simpa only [Returns, ReturnsWithPrivate, sep_emp] using
    completeWithPrivate (fun _ => emp) LaceImage.code (entry := .head _) rfl rfl (fun h => h) (verified h) ok

private theorem startAddress (p q : Program) [layout : Kraken.WellFormedLayout (p ++ q)] :
    (p ++ q).toExecutable.addrOf 0 = (letI := layout.take p; p.toExecutable).addrOf 0 := by
  rfl

/-- As above, for a standalone engine linked with a separately verified model. -/
theorem verified_call_extension (model : Program)
    [layout : Kraken.WellFormedLayout (LaceImage.code ++ model)]
    (prefix_eq : (letI := layout.take LaceImage.code; LaceImage.code.toExecutable) =
      LaceImage.code.toExecutable)
    (h : Provides (step1 (LaceImage.code ++ model).toExecutable) edges)
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out) :
    Returns (LaceImage.code ++ model) (by exact .head _) root count words out := by
  simpa only [Returns, ReturnsWithPrivate, sep_emp] using
    completeWithPrivate (fun _ => emp) (LaceImage.code ++ model) (entry := .head _) rfl
      ((startAddress LaceImage.code model).trans (congrArg (fun e : Executable => e.addrOf 0) prefix_eq))
      (extend model prefix_eq) (verified_extension model prefix_eq h) ok

/-- Same linked search with a separately verified, stateful provider. -/
theorem verified_call_with_private (I : MachineData → Mem 64 → Prop) (model : Program)
    [layout : Kraken.WellFormedLayout (LaceImage.code ++ model)]
    (prefix_eq : (letI := layout.take LaceImage.code; LaceImage.code.toExecutable) =
      LaceImage.code.toExecutable)
    (h : ∀ t, ProvidesWithPrivate (step1 (LaceImage.code ++ model).toExecutable) edges t (I t))
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out) :
    ReturnsWithPrivate I (LaceImage.code ++ model) (by exact .head _) root count words out :=
  completeWithPrivate I (LaceImage.code ++ model) (entry := .head _) rfl
      ((startAddress LaceImage.code model).trans (congrArg (fun e : Executable => e.addrOf 0) prefix_eq))
      (extend model prefix_eq) (fun t => verified_private_extension model prefix_eq (h t)) ok

end GenericLasso.Packed.X64
