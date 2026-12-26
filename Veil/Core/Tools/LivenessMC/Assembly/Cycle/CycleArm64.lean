module

public import Correctness
public import CallArm64
public import LegalArm64
public import EncodingArm64

@[expose] public section

namespace GenericLasso.Fast.Arm64
open GenericLace.Native GenericLace.Native.Arm64
open Kraken (WellFormedLayout)
open Kraken.AArch64

/-- The linked function runs the whole search. Only the initial keys and
fresh storage are supplied by the caller. There are no Lean callbacks. -/
theorem implements_lasso {ρ σ κ : Type} (m : LassoSpec.Model ρ σ κ)
    (code : Program) [WellFormedLayout (prog code)] {bytes : List UInt8}
    {keys : List W} {roots : Lean.Name → List W} {rows : Rows}
    (linked : encoding (prog code) = some bytes)
    (task : Task m keys roots rows)
    {witness : Witness σ} (decodes : WitnessCorrect m roots rows witness)
    (machine : ∀ t, Provider (driver code t) keys rows) :
    encoding (prog code) = some bytes ∧
    m.params.violatedAssumptions m.theoryValue = [] ∧
    ∀ p ∈ m.properties, ∃ raw answer,
      Returns (prog code) keys (roots p.name) 0xffffffffffffffff raw ∧
      report witness p.name raw = some answer ∧
      m.Sound p answer := by
  refine ⟨linked, task.assumptions, ?_⟩
  suffices h : Checks m (.ofNat 64 (keys.length + 1)) (report witness)
      (fun name => Returns (prog code) keys (roots name)) from
    fun p hp => h.conclusive p hp (BitVec.allOnes 64) (BitVec.not_lt.mp BitVec.not_allOnes_lt)
  apply task.checks decodes
  intro p hp fuel
  have member := task.member p hp
  have small := task.small p hp
  refine ⟨?_, logged_outside task.valid member fuel.toNat, .head _, ?_⟩
  · intro ra
    obtain ⟨t, ready⟩ := exists_call task.valid.nodup task.size task.aligned (roots p.name)
      (Nat.lt_trans small (by decide : 2^24 < 2^40)) fuel ra
    exact ⟨_, _, _, _, t, ready⟩
  intro head base ptr R ra t pre
  refine eventually_weaken _ _ _ _ ?_
    (checks code task.valid machine (roots p.name) member small fuel head base ptr R ra t pre)
  rintro ⟨u, pc⟩ ⟨hpc, h, n, q, ret, value, bad⟩
  refine ⟨hpc, ?_, bad, h, n, q, ret⟩
  change u.regs.X0.toBitVec.toNat = _
  rw [show u.regs.X0.toBitVec = _ from value, BitVec.toNat_ofNat, logged_code,
    Nat.mod_eq_of_lt (search_bound task.valid member fuel.toNat)]

end GenericLasso.Fast.Arm64
