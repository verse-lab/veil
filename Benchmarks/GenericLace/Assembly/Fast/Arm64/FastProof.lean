import FastImage
import Walk
import Kraken.Tactics

namespace GenericLace.Fast.Arm64
open GenericLace.Native
open Kraken.AArch64 Kraken.AArch64.Stack Kraken.AArch64.AAPCS64
open Std.ExtHashMap

abbrev Inputs (fuel : W) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData) : Prop :=
  AAPCS64.Call 0 R ra t ∧ ArgU64 t fuel ∧ t.regs.X1.toBitVec = 8

theorem exists_call (fuel : W) (ra : Int64) : ∃ t, Inputs fuel emp ra t := by
  let t : MachineData := {
    regs := { SP := 0x10000, X30 := .ofBitVec ra.toBitVec, X0 := .ofBitVec fuel, X1 := 8 }
    dmem := ∅ }
  refine ⟨t, ⟨?_, rfl, ?_⟩, rfl, rfl⟩
  · exact show (0x10000 : Nat) % 16 = 0 by decide
  · simp only [Owned.zero, emp_sep]
    rfl

/-- X0 and X1 carry the previous and violating keys. -/
def Returns (fuel : W) (pair : W × W) : Prop :=
  letI := FastImage.layout
  (∀ ra, ∃ t, Inputs fuel emp ra t) ∧
  ∃ entry : "lace_fast" ∈ Kraken.Program.labels FastImage.code,
    ∀ R ra, CallSpec FastImage.code "lace_fast" ra (Inputs fuel R ra)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ (s.regs.X0.toBitVec, s.regs.X1.toBitVec) = pair) entry

-- The exhaustion and violation exits use the same return convention.
local macro "returnEdge " hlr:ident hmem:ident : tactic =>
  `(tactic|
    sym => kstep; tactic =>
    refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, $hmem⟩, ?_⟩
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, ($hlr)]
      exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
    · simp (config := { zetaDelta := true }) [*, walk])

#guard_msgs (drop info) in
set_option maxHeartbeats 1600000 in
theorem machine (fuel : W) : Returns fuel (walk fuel.toNat 0 8) := by
  letI := FastImage.layout
  have entry : "lace_fast" ∈ Kraken.Program.labels FastImage.code := .head _
  refine ⟨exists_call fuel, entry, ?_⟩
  intro R ra
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, hf, hk⟩
  sym => kstep 3; tactic =>
  rename_i a
  have exhausted : (a == 0) = true ↔ fuel = 0 := by
    simp (config := { zetaDelta := true }) [hf]
  simp only [exhausted]
  split
  · returnEdge hlr hmem
  -- The root is safe. Execute toggle and follow the backward branch.
  rename_i positive
  sym => kstep 2; tactic =>
  rename_i b
  simp only [show (b == 0) = false by
    simp (config := { zetaDelta := true }) [hk], Bool.false_eq_true, ite_false]
  sym => kstep 5; tactic =>
  rename_i c
  have last : (c == 0) = true ↔ fuel = 1 := by
    simp (config := { zetaDelta := true }) [hf, BitVec.sub_eq_iff_eq_add]
  simp only [last]
  split
  · returnEdge hlr hmem
  -- The second expansion reaches the violating state.
  rename_i more
  sym => kstep 2; tactic =>
  rename_i d
  simp only [show (d == 0) = true by simp (config := { zetaDelta := true }) [hk], ite_true]
  rw [fuel_succ_succ positive more]
  returnEdge hlr hmem

theorem linked_correct :
    letI := FastImage.layout
    GenericLace.Native.Arm64.encoding FastImage.code = some FastImage.bytes ∧
    Checks Flip.assemblyModel 2 recoverEdge Returns := by
  letI := FastImage.layout
  exact ⟨FastImage.encoded, checks_flip machine⟩

open Lean in
run_meta do
  let used ← collectAxioms ``linked_correct
  unless used.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms in linked_correct: {used}"
  IO.println s!"GenericLace.Fast.Arm64.linked_correct uses {used}"

end GenericLace.Fast.Arm64
