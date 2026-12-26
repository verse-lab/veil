module

public import Actions
public import EncodingX64

@[expose] public section

namespace GenericLasso.X64

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

/-- The packed state and successor index arrive in RDI and RSI. -/
abbrev Inputs (k i : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  SysV.Call 0 R ra t ∧ ArgU64 t k ∧ t.regs.rsi.toBitVec = i

/-- A stack containing just the return address suffices for every input. -/
theorem exists_call (k i : BitVec 64) (ra : Int64) : ∃ t, Inputs k i emp ra t := by
  let t : MachineData := {
    regs := { rsp := 0x10008, rdi := .ofBitVec k, rsi := .ofBitVec i }
    dmem := (Int.toBytes 8 ra.toBitVec.toInt).At 0x10008 }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl⟩
  · exact show (0x10008 : Nat) % 16 = 8 by decide
  · simp only [Owned.zero, sep_emp]
    rfl

/-- The function is callable and returns the indicated word in RAX for every
legal System V call, preserving the caller's frame and callee-saved registers. -/
def ReturnsAt (label : String) (program : Program) [WellFormedLayout program] (k i out : BitVec 64) : Prop :=
  (∀ ra, ∃ t, Inputs k i emp ra t) ∧
  ∃ entry : label ∈ Kraken.Program.labels program,
    ∀ R ra, CallSpec program label ra (Inputs k i R ra)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s out) entry

abbrev Returns := ReturnsAt "lasso_next"

open GenericLace.Native.X64 in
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

end GenericLasso.X64
