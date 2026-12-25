module

public import DriverArm64
public import Refine

@[expose] public section

namespace GenericLace.Native.Arm64

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec
open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.AAPCS64

/-- The only machine predicate in the public specification. Legal inputs
exist, and every legal call returns the same word and restores the ABI,
the initial array and the caller's disjoint memory. -/
def Returns (program : Program) [WellFormedLayout program] (keys initial : List W)
    (fuel : W) (code : Nat) : Prop :=
  (∀ ra, ∃ boundary markers rootsAddr R cpu,
    Inputs keys initial fuel boundary markers rootsAddr R ra cpu) ∧
  ∃ entry : "lace" ∈ Kraken.Program.labels program,
    ∀ boundary markers rootsAddr R ra,
      CallSpec program "lace" ra
        (Inputs keys initial fuel boundary markers rootsAddr R ra)
        (fun before after =>
          after.regs.X0.toNat = code ∧
          ∃ head free seen queue,
            AAPCS64.Ret 0 (arena markers head free keys seen queue
              (wordsAt rootsAddr initial ⋆ R)) ra before after) entry

variable (provider : Program) [WellFormedLayout (prog provider)] {ρ σ κ : Type}

/-- The machine returns Lace's result tag. Decoding the tag gives the full
Lace answer, using replay for violation details. The caller retains its frame. -/
def LaceCall (keys initial : List W) (m : Model ρ σ κ) : Prop :=
  ∀ (fuel head base ptr : W) (R : Mem 64 → Prop) (ra : Int64),
    CallSpec (prog provider) "lace" ra
      (Inputs keys initial fuel head base ptr R ra)
      (fun t u => ∃ (h : W) (n : Nat) (seen q : List W),
        AAPCS64.Ret 0 (arena base h n keys seen q (wordsAt ptr initial ⋆ R)) ra t u ∧
        some u.regs.X0.toNat = checkedTag (m.check fuel.toNat) ∧
        restore m fuel.toNat u.regs.X0.toNat = m.check fuel.toNat) (by exact .head _)

/-- The only model-specific machine proof is the implementation of each row. -/
theorem implements_lace {m : Model ρ σ κ} {pack : σ → W} {rows : Rows} {roots : List σ}
    {keys : List W} (valid : Valid keys rows) (member : roots.map pack ⊆ keys)
    (small : (roots.map pack).length < 2^64)
    (impl : ImplementsRows m pack rows roots)
    (model : ∀ t, Provider (driver provider t) keys rows) :
    LaceCall provider keys (roots.map pack) m := by
  intro fuel head base ptr R ra t pre
  refine eventually_weaken _ _ _ _ ?_
    (checks provider valid model (roots.map pack) member small fuel head base ptr R ra t pre)
  rintro ⟨u, pc⟩ ⟨hpc, h, n, seen, q, ret, value⟩
  have eq : u.regs.X0.toNat = search rows fuel.toNat (start (roots.map pack)) := by
    change u.regs.X0.toBitVec.toNat = _
    rw [show u.regs.X0.toBitVec = _ from value, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (search_bound valid member fuel.toNat)]
  refine ⟨hpc, h, n, seen, q, ret, ?_, ?_⟩
  · exact (congrArg some eq).trans (search_tag m pack rows roots impl _)
  · change restore m fuel.toNat u.regs.X0.toNat = _
    rw [eq, restore_search_eq m pack rows roots impl]

/-- A concrete implementation proof discharges the public specification
once the caller exhibits legal inputs. No replay is used to identify the word. -/
theorem LaceCall.matchesLace {provider : Program} [WellFormedLayout (prog provider)]
    {m : Model ρ σ κ} {pack : σ → W} {rows : Rows}
    {roots : List σ} {keys : List W}
    (call : LaceCall provider keys (roots.map pack) m)
    (impl : ImplementsRows m pack rows roots)
    (legal : ∀ fuel ra, ∃ head base ptr R t, Inputs keys (roots.map pack) fuel head base ptr R ra t) :
    MatchesLace m (Returns (prog provider) keys (roots.map pack)) := by
  apply matchesLace_of_checkedTag
  intro fuel
  refine ⟨_, ⟨legal fuel, .head _, ?_⟩, search_tag m pack rows roots impl fuel.toNat⟩
  intro head base ptr R ra t pre
  refine eventually_weaken _ _ _ _ ?_ (call fuel head base ptr R ra t pre)
  rintro ⟨u, pc⟩ ⟨hpc, h, n, seen, q, ret, value, _⟩
  exact ⟨hpc, Option.some.inj (value.trans (search_tag m pack rows roots impl _).symm),
    h, n, seen, q, ret⟩

end GenericLace.Native.Arm64

#print axioms GenericLace.Native.Arm64.implements_lace
