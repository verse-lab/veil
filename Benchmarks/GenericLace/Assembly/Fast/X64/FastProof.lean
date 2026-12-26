import FastImage
import Walk
import Kraken.Tactics
import Kraken.X64.Sep

namespace GenericLace.Fast.X64
open GenericLace.Native
open Kraken.X64 Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

abbrev Inputs (fuel : W) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  SysV.Call 0 R ra t ∧ ArgU64 t fuel ∧ t.regs.rsi.toBitVec = 8

theorem exists_call (fuel : W) (ra : Int64) : ∃ t, Inputs fuel emp ra t := by
  let t : MachineData := {
    regs := { rsp := 0x10008, rdi := .ofBitVec fuel, rsi := 8 }
    dmem := (Int.toBytes 8 ra.toBitVec.toInt).At 0x10008 }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl⟩
  · exact show (0x10008 : Nat) % 16 = 8 by decide
  · simp only [Owned.zero, sep_emp]
    rfl

/-- RAX and RDX carry the previous and violating keys. -/
def Returns (fuel : W) (pair : W × W) : Prop :=
  letI := FastImage.layout
  (∀ ra, ∃ t, Inputs fuel emp ra t) ∧
  ∃ entry : "lace_fast" ∈ Kraken.Program.labels FastImage.code,
    ∀ R ra, CallSpec FastImage.code "lace_fast" ra (Inputs fuel R ra)
      (fun t s => SysV.Ret 0 R ra t s ∧ (s.regs.rax.toBitVec, s.regs.rdx.toBitVec) = pair) entry

private theorem dec_fuel (x : W) :
    BitVec.ofNat 64 ((18446744073709551615 + x.toNat) % 18446744073709551616) = x - 1#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm]
  apply BitVec.eq_of_toNat_eq
  simp

-- The exhaustion and violation exits use the same return convention.
local macro "returnEdge " hdf:ident hmem:ident : tactic =>
  `(tactic|
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨?_, $hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · exact Owned.intro $hmem (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) [*, walk])

#guard_msgs (drop info) in
set_option maxHeartbeats 1600000 in
theorem machine (fuel : W) : Returns fuel (walk fuel.toNat 0 8) := by
  letI := FastImage.layout
  have entry : "lace_fast" ∈ Kraken.Program.labels FastImage.code := .head _
  refine ⟨exists_call fuel, entry, ?_⟩
  intro R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, hf, hk⟩
  sym => kstep 4; tactic =>
  rename_i a _
  have exhausted : (a == BitVec.zero 64) = true ↔ fuel = 0 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hf]
  simp only [exhausted]
  split
  · returnEdge hdf hmem
  -- The root is safe. Execute toggle and follow the backward branch.
  rename_i positive
  sym => kstep 2; tactic =>
  rename_i b _
  simp only [show (b == BitVec.zero 64) = false by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk], Bool.false_eq_true, ite_false]
  sym => kstep 6; tactic =>
  rename_i c _
  have last : (c == BitVec.zero 64) = true ↔ fuel = 1 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, hf, dec_fuel, BitVec.sub_eq_iff_eq_add]
  simp only [last]
  split
  · returnEdge hdf hmem
  -- The second expansion reaches the violating state.
  rename_i more
  sym => kstep 2; tactic =>
  rename_i d _
  simp only [show (d == BitVec.zero 64) = true by
    simp (config := { zetaDelta := true }) [BitVec.zero, hk], ite_true]
  rw [fuel_succ_succ positive more]
  returnEdge hdf hmem

theorem linked_correct :
    letI := FastImage.layout
    GenericLace.Native.X64.encoding FastImage.code = some FastImage.bytes ∧
    Checks Flip.assemblyModel 2 recoverEdge Returns := by
  letI := FastImage.layout
  exact ⟨FastImage.encoded, checks_flip machine⟩

open Lean in
run_meta do
  let used ← collectAxioms ``linked_correct
  unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms in linked_correct: {used}"
  IO.println s!"GenericLace.Fast.X64.linked_correct uses {used}"

end GenericLace.Fast.X64
