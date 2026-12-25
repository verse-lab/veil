module

public import LaceArm64
import all Kraken.Separation

public section

open LaceSpec Std.ExtHashMap
namespace LaceSpec.Binary

/-- AAPCS64 carries the return address in X30, so an aligned empty stack suffices. -/
theorem legalArm64 (x : Word) (ra : Int64) :
    ∃ t : MachineData, Arm64.call 0 emp ra t ∧ Arm64.first t x := by
  let t : MachineData := { regs := { X0 := .ofBitVec x, X30 := .ofBitVec ra.toBitVec } }
  refine ⟨t, ⟨rfl, rfl, ?_⟩, rfl⟩
  rw [sep_emp, Kraken.Stack.Reserve, Kraken.Stack.Owned.zero]
  rfl

/-- With no remaining directive, Kraken returns the unchanged machine state. -/
theorem stopArm64 (e : Executable) (s : MachineState)
    (empty : e.directivesAtAddress s.pc = []) (post : MachineState → Prop) :
    (Executable.step e s .done).All post → post s := by
  unfold Executable.step
  rw [empty]
  exact id

theorem singleArm64 (t : MachineData) (x y : Word)
    (hx : Arm64.result t x) (hy : Arm64.result t y) : x = y :=
  Eq.trans (Eq.symm hx) hy

end LaceSpec.Binary
