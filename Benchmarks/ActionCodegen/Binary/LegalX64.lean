module

public import LaceX64

public section

open LaceSpec Std.ExtHashMap
namespace LaceSpec.Binary

/-- RSP = 8 gives the required SysV entry alignment. The return address occupies
the only eight bytes in the memory witness. -/
theorem legalX64 (x : Word) (ra : Int64) :
    ∃ t : MachineData, X64.call 0 emp ra t ∧ X64.first t x := by
  let t : MachineData := {
    regs := { rdi := .ofBitVec x, rsp := 8 }
    dmem := (Int.toBytes 8 ra.toBitVec.toInt).At 8
  }
  refine ⟨t, ⟨rfl, rfl, ?_⟩, rfl⟩
  rw [sep_emp, Kraken.Stack.Reserve, Kraken.Stack.Owned.zero, sep_emp]
  rfl

/-- With no remaining directive, Kraken returns the unchanged machine state. -/
theorem stopX64 (e : Executable) (s : MachineState)
    (empty : e.directivesAtAddress s.pc = []) (post : MachineState → Prop) :
    (Executable.step e s .done).All post → post s := by
  unfold Executable.step
  rw [empty]
  exact id

theorem singleX64 (t : MachineData) (x y : Word)
    (hx : X64.result t x) (hy : X64.result t y) : x = y :=
  Eq.trans (Eq.symm hx) hy

end LaceSpec.Binary
