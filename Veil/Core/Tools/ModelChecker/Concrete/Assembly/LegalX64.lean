module

public import ArenaInit
public import CodeX64

public section

namespace GenericLace.Native.X64
open Std.ExtHashMap

variable {keys : List W} (nd : keys.Nodup) (size : keys.length < 2^40)
  (bounds : ∀ k ∈ keys, k.toNat % 8 = 0 ∧ k.toNat < 2^40)

include nd size bounds

open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV

/-- A legal System V call for every fuel word and bounded list of initial keys.
The return address occupies an eight-byte stack slot disjoint from the arena. -/
theorem exists_call (roots : List W) (small : roots.length < 2^40) (fuel : W) (ra : Int64) :
    ∃ t, Inputs keys roots fuel (2^45) 0x20000 (2^42) emp ra t := by
  obtain ⟨m, hm⟩ := InputsMem.exists_return nd size bounds roots small ra
  let t : MachineData := {
    regs := { rsp := 0x10008, rdi := .ofBitVec fuel, rsi := .ofBitVec (2^45),
              rdx := 0x20000, rcx := .ofBitVec (2^42),
              r8 := .ofBitVec (.ofNat 64 roots.length) }
    dmem := m }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact show (0x10008 : Nat) % 16 = 8 by decide
  · simp only [Owned.zero, emp_sep]
    rw [sep_comm]
    exact hm.extract

end GenericLace.Native.X64
