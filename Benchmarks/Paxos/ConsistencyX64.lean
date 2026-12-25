module

import Kraken.Tactics
import Kraken.X64.Parser
import Kraken.X64.Sep
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV
public import Consistency

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.Parser Kraken.X64.Stack Kraken.X64.SysV
open Std.ExtHashMap

@[expose] public section

namespace PaxosVotes.X64

def prog : Program := ⸨prog|
paxos_consistency:
  movq %rdi, %rax
  movq %rdi, %rcx
  movq %rdi, %rdx
  shrq $16, %rcx
  shrq $32, %rdx
  andq %rcx, %rax
  orq %rcx, %rdi
  andq %rdx, %rdi
  orq %rdi, %rax
  andq $65535, %rax
  movq %rax, %rcx
  shrq $8, %rcx
  orq %rcx, %rax
  movq %rax, %rcx
  shrq $4, %rcx
  orq %rcx, %rax
  andq $7, %rax
  movq %rax, %rcx
  decq %rcx
  andq %rcx, %rax
  ret⸩

/-- The zero-sized label is directive 0. Real instructions start at index 1. -/
@[instance_reducible] def placement (pc : Int64) : WellFormedLayout prog where
  start := pc
  instrSize i := match i with
    | 4 | 5 | 12 | 15 | 17 => 4
    | 10 => 6
    | 21 => 1
    | _ => 3
  instrSize_pos i := by split <;> decide
  no_overflow := by
    simp [prog, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
  unique_labels := by decide +kernel

theorem layout : Nonempty (WellFormedLayout prog) := ⟨placement 0⟩

-- A shift by any of the four immediates leaves AF and OF undefined.
-- Keep both flags universally quantified when resuming symbolic execution.
local macro "resolveShift " amount:num : tactic => `(tactic|
  (rename_i count
   have h : count = ($amount : Nat) := rfl
   simp only [h, show ($amount : Nat) < 64 by decide,
     show ($amount == (0 : Nat)) = false by decide,
     show ($amount == (1 : Nat)) = false by decide,
     Bool.false_eq_true, ite_true, ite_false]
   intro af oflag))

set_option maxHeartbeats 4000000 in
theorem correct [WellFormedLayout prog] (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "paxos_consistency" ra
      (fun t => SysV.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => SysV.Ret 0 R ra t s ∧ RetU64 s (PaxosVotes.check x)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hdf, hmem⟩, harg⟩
  sym => kstep; tactic =>
  resolveShift 16
  sym => kstep; tactic =>
  resolveShift 32
  sym => kstep; tactic =>
  resolveShift 8
  sym => kstep; tactic =>
  resolveShift 4
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact Owned.intro hmem (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true }) only [harg, PaxosVotes.check, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

end PaxosVotes.X64

#print axioms PaxosVotes.X64.correct
