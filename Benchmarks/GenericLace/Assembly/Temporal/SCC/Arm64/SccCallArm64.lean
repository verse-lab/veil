module

public import SccCall
public import KernelArm64

@[expose] public section

namespace GenericLasso.Packed.Arm64

open GenericLace.Native GenericLace.Native.Arm64 GenericLasso.SCC
open Kraken.AArch64 Kraken.AArch64.Stack Std.ExtHashMap

attribute [local instance] LaceImage.layout

set_option maxRecDepth 8192

/-- An AAPCS64 call to the SCC checker. X0, X1 and X2 carry the table,
the encoded root and the counter. X0 and X1 carry the two result words.
The caller receives the entire final table and its own disjoint frame. -/
def Returns (image : Program) [Kraken.WellFormedLayout image]
    (entry : "lasso_scc" ∈ Kraken.Program.labels image)
    (root count : W) (words : Array W) (out : SCC.Result) : Prop :=
  ∀ (base : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec image "lasso_scc" ra
      (fun t => AAPCS64.Call 0 (wordsAt base words.toList ⋆ R) ra t ∧
        AAPCS64.ArgU64 t base ∧ t.regs.X1.toBitVec = root ∧ t.regs.X2.toBitVec = count)
      (fun t u => AAPCS64.Ret 0 (wordsAt base out.words.toList ⋆ R) ra t u ∧
        AAPCS64.RetU64 u out.v ∧ u.regs.X1.toBitVec = out.t) entry

/-- The extra region can contain a plug-in stack and mutable model state.
Its invariant may refer to the entry registers, including the stack pointer. -/
def ReturnsWithPrivate (I : MachineData → Mem 64 → Prop) (image : Program) [Kraken.WellFormedLayout image]
    (entry : "lasso_scc" ∈ Kraken.Program.labels image)
    (root count : W) (words : Array W) (out : SCC.Result) : Prop :=
  ∀ (base : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec image "lasso_scc" ra
      (fun t => AAPCS64.Call 0 (wordsAt base words.toList ⋆ (R ⋆ I t)) ra t ∧
        AAPCS64.ArgU64 t base ∧ t.regs.X1.toBitVec = root ∧ t.regs.X2.toBitVec = count)
      (fun t u => AAPCS64.Ret 0 (wordsAt base out.words.toList ⋆ (R ⋆ I t)) ra t u ∧
        AAPCS64.RetU64 u out.v ∧ u.regs.X1.toBitVec = out.t) entry

variable {edges : Edges} {out : SCC.Result} {fuel : Nat} {root count : W} {words : Array W}

private theorem completeWithPrivate (I : MachineData → Mem 64 → Prop)
    (image : Program) [Kraken.WellFormedLayout image]
    {entry : "lasso_scc" ∈ Kraken.Program.labels image}
    (first : image.findIdx? (·.isLabel "lasso_scc") = some 0)
    (startPC : image.toExecutable.addrOf 0 = LaceImage.code.toExecutable.addrOf 0)
    (impl : ∀ orig, Implements (cpuFor (step1 image.toExecutable) orig) edges program (I orig))
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out) :
    ReturnsWithPrivate I image entry root count words out := by
  intro base R ra
  erw [CallSpec, Kraken.CallSpec.eq_of_findIdx? first]
  rintro t ⟨⟨-, hlr, hmem⟩, hb, hv, ht⟩
  simp only [Owned.zero, emp_sep] at hmem
  have start : (cpuFor (step1 image.toExecutable) t).atOp 0
      ⟨base, root, count, t.regs.X3.toBitVec, t.regs.X4.toBitVec, t.regs.X5.toBitVec,
        t.regs.X6.toBitVec, t.regs.X7.toBitVec, t.regs.X8.toBitVec⟩
      t.dmem ⟨t, image.toExecutable.addrOf 0⟩ :=
    ⟨startPC, rfl, by simp [frame, AAPCS64.SavedRegs], hb, hv, ht, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine eventually_weaken _ _ _ _ ?_ ((impl t).callWithPrivate ok start hmem)
  rintro ⟨u, pc⟩ ⟨m, ⟨hpc, hm, ⟨hsp, -, hregs⟩, v, t'⟩, memory⟩
  dsimp only at hpc hm hsp hregs v t'
  subst m
  refine ⟨Int64.toBitVec_inj.mp (hpc.trans hlr),
    ⟨congrArg UInt64.toBitVec hsp, hregs, ?_⟩, v, t'⟩
  simp only [Owned.zero, emp_sep]
  exact memory

/-- A complete call to the linked image for any model providing its edges. -/
theorem verified_call (h : EdgeProvider edges)
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out) :
    Returns LaceImage.code (by exact .head _) root count words out := by
  simpa only [Returns, ReturnsWithPrivate, sep_emp] using
    completeWithPrivate (fun _ => emp) LaceImage.code (entry := .head _) rfl rfl (verified h) ok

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
      (verified_extension model prefix_eq h) ok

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
      (fun t => verified_private_extension model prefix_eq (h t)) ok

end GenericLasso.Packed.Arm64
