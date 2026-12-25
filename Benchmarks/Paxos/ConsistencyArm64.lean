module

import Kraken.Tactics
import Kraken.AArch64.Parser
import Kraken.AArch64.Sep
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64
public import Consistency

-- Call and return proof adapted from Kraken/AArch64/Examples/CallConv/AAPCS64Inc.lean.
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.Parser Kraken.AArch64.AAPCS64

@[expose] public section

namespace PaxosVotes.Arm64

/-- Each column in the three 16-bit lanes records one ballot and value.
    Find columns with a majority, combine ballots, then clear the first
    chosen value. A nonzero remainder witnesses conflicting decisions. -/
def prog : Program := ⸨prog|
paxos_consistency:
  and x1, x0, x0, lsr #16
  orr x2, x0, x0, lsr #16
  and x2, x2, x0, lsr #32
  orr x1, x1, x2
  and x1, x1, #0xffff
  orr x1, x1, x1, lsr #8
  orr x1, x1, x1, lsr #4
  and x0, x1, #7
  sub x1, x0, #1
  and x0, x0, x1
  ret⸩

/-- Four bytes per instruction, with a zero-size procedure label. -/
@[instance_reducible] def placement (pc : Int64) : WellFormedLayout prog where
  start := pc
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    simp [prog, Kraken.Program.size, List.mapIdx, List.mapIdx.go, Kraken.Layout.size]
  unique_labels := by decide +kernel

theorem layout : Nonempty (WellFormedLayout prog) := ⟨placement 0⟩

/-- For every input word the function returns the exact mask computed by
    `PaxosVotes.check` in X0. It uses no stack space and preserves the
    caller's memory, stack pointer and callee-saved integer registers. -/
theorem correct [WellFormedLayout prog] (x : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) :
    CallSpec prog "paxos_consistency" ra
      (fun t => AAPCS64.Call 0 R ra t ∧ ArgU64 t x)
      (fun t s => AAPCS64.Ret 0 R ra t s ∧ RetU64 s (PaxosVotes.check x)) (by decide) := by
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro t ⟨⟨-, hlr, hmem⟩, harg⟩
  sym => kstep; tactic =>
  refine Eventually.done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hmem⟩, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self, harg,
      show (Int64.toInt 0).toNat = 0 from rfl, BitVec.shiftLeft_zero]
    rfl

end PaxosVotes.Arm64
