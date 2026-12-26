module

public import ArenaInit
public import CodeArm64

public section

namespace GenericLace.Native.Arm64
open Std.ExtHashMap

variable {keys : List W} (nd : keys.Nodup) (size : keys.length < 2^40)
  (bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40)

include nd size bounds

open Kraken.AArch64 Kraken.AArch64.Stack Kraken.AArch64.AAPCS64

/-- A legal AAPCS64 call for every fuel word and bounded list of initial keys.
The return address occupies the link register X30. -/
theorem exists_call (roots : List W) (small : roots.length < 2^40) (fuel : W) (ra : Int64) :
    ∃ t, Inputs keys roots fuel (2^45) 0x20000 (2^42) emp ra t := by
  obtain ⟨m, hm⟩ := InputsMem.exists_empty nd size bounds roots small
  let t : MachineData := {
    regs := { SP := 0x10000, X30 := .ofBitVec ra.toBitVec, X0 := .ofBitVec fuel,
              X1 := .ofBitVec (2^45), X2 := 0x20000, X3 := .ofBitVec (2^42),
              X4 := .ofBitVec (.ofNat 64 roots.length) }
    dmem := m }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact show (0x10000 : Nat) % 16 = 0 by decide
  · simp only [Owned.zero, emp_sep]
    exact hm

end GenericLace.Native.Arm64
