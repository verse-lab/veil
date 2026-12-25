module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

-- Independent submissions. Each proof describes what its own code returns.
-- The caller checks whether that result implements the requested action.
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

@[expose] public section

namespace SubmissionX64

def program (value : BitVec 64) : Program := ⸨prog|
actions:
  movabsq $❰.int64 (.ofBitVec value)❱, %rax
  ret⸩

theorem layout (value : BitVec 64) : Nonempty (WellFormedLayout (program value)) := by
  exact ⟨{
    start := 0
    instrSize := fun i => if i = 1 then 10 else 1
    instrSize_pos := fun i => by split <;> decide
    no_overflow := by
      simp [program, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
    unique_labels := by simp [program, Kraken.Program.labels]
  }⟩

-- Call and return proofs adapted from Kraken/X64/Examples/CallConv/SysVInc.lean.
theorem returns (value : BitVec 64) [WellFormedLayout (program value)]
    (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec (program value) "actions" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s value)
      (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, -⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [Int64.toBitVec_ofBitVec]

def copy : Program := ⸨prog|
actions:
  movq %rdi, %rax
  ret⸩

theorem copy_layout : Nonempty (WellFormedLayout copy) := by
  exact ⟨{
    start := 0
    instrSize := fun i => if i = 1 then 3 else 1
    instrSize_pos := fun i => by split <;> decide
    no_overflow := by
      simp [copy, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
    unique_labels := by simp [copy, Kraken.Program.labels]
  }⟩

theorem copy_returns [WellFormedLayout copy] (x : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec copy "actions" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s x)
      (by exact .head _) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · exact harg

end SubmissionX64
