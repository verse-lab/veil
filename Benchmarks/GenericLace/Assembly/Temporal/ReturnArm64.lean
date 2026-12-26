module

public import Actions
public import EncodingArm64
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Arm64

open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Stack Kraken.AArch64.AAPCS64
open Std.ExtHashMap

/-- The packed state and successor index arrive in X0 and X1. -/
abbrev Inputs (k i : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  AAPCS64.Call 0 R ra t ∧ ArgU64 t k ∧ t.regs.X1.toBitVec = i

/-- An empty frame and the return address in X30 suffice for every input. -/
theorem exists_call (k i : BitVec 64) (ra : Int64) : ∃ t, Inputs k i emp ra t := by
  let t : MachineData := {
    regs := { SP := 0x10000, X30 := .ofBitVec ra.toBitVec, X0 := .ofBitVec k, X1 := .ofBitVec i }
    dmem := ∅ }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl⟩
  · exact show (0x10000 : Nat) % 16 = 0 by decide
  · simp only [Owned.zero, emp_sep]
    rfl

/-- The function is callable and returns the indicated word in X0 for every
legal AAPCS64 call, preserving the caller's frame and callee-saved registers. -/
def ReturnsAt (label : String) (program : Program) [WellFormedLayout program] (k i out : BitVec 64) : Prop :=
  (∀ ra, ∃ t, Inputs k i emp ra t) ∧
  ∃ entry : label ∈ Kraken.Program.labels program,
    ∀ R ra, CallSpec program label ra (Inputs k i R ra)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s out) entry

abbrev Returns := ReturnsAt "lasso_next"

open GenericLace.Native.Arm64 in
/-- For any concrete Veil model and any linked program, it suffices to
prove the model's labelled rows and the function's calling convention.
The conclusion includes the complete result of Lean's Lasso search. -/
theorem implements_lasso {ρ σ κ : Type} (model : LassoSpec.Model ρ σ κ)
    (program : Program) [WellFormedLayout program] {bytes : List UInt8}
    {pack : σ → Word} {unpack : Word → Option (κ × σ)} {next : Word → Word → Word}
    (linked : encoding program = some bytes)
    (actions : Implements model pack unpack next)
    (machine : ∀ k i, Returns program k i (next k i)) :
    let decoded := decodeActions pack unpack next
    encoding program = some bytes ∧
    (∀ k i, Returns program k i (next k i)) ∧
    (∀ s, decoded s = model.successors s) ∧
    model.checkWith decoded = model.check :=
  ⟨linked, machine, actions.actions, model.checkWith_eq actions.actions⟩

end GenericLasso.Arm64
