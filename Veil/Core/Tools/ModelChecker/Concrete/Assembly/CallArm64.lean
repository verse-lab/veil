module

public import DriverArm64
public import Decode

@[expose] public section

namespace GenericLace.Native.Arm64

open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec
open Std.ExtHashMap
open Kraken (WellFormedLayout)
open Kraken.AArch64 Kraken.AArch64.AAPCS64

/-- Every legal call returns the verdict, failing key and first-discovery
log. The caller retains the initial array and its disjoint memory. The log
is extended by zero outside the allocated keys. -/
def ReturnsOnLegalInputs (program : Program) [WellFormedLayout program] (keys initial : List W)
    (fuel : W) (out : Output) : Prop :=
  (∀ k ∉ keys, out.marks k = 0) ∧
  ∃ entry : "lace" ∈ Kraken.Program.labels program,
    ∀ boundary markers rootsAddr R ra,
      CallSpec program "lace" ra
        (Inputs keys initial fuel boundary markers rootsAddr R ra)
        (fun before after =>
          after.regs.X0.toNat = out.code ∧
          after.regs.X1.toBitVec = out.bad ∧
          ∃ head free queue,
            AAPCS64.Ret 0 (arena markers head free keys out.marks queue
              (wordsAt rootsAddr initial ⋆ R)) ra before after) entry

/-- Legal inputs exist and the returned data is independent of buffer placement. -/
def Returns (program : Program) [WellFormedLayout program] (keys initial : List W)
    (fuel : W) (out : Output) : Prop :=
  (∀ ra, ∃ boundary markers rootsAddr R cpu,
    Inputs keys initial fuel boundary markers rootsAddr R ra cpu) ∧
  ReturnsOnLegalInputs program keys initial fuel out

/-- The caller supplies a private region for the provider. The same
invariant, indexed by the entry machine data, holds on return. -/
def ReturnsWithPrivateOnLegalInputs (program : Program) [WellFormedLayout program]
    (I : MachineData → Mem 64 → Prop) (keys initial : List W)
    (fuel : W) (out : Output) : Prop :=
  (∀ k ∉ keys, out.marks k = 0) ∧
  ∃ entry : "lace" ∈ Kraken.Program.labels program,
    ∀ boundary markers rootsAddr R ra,
      CallSpec program "lace" ra
        (fun before => Inputs keys initial fuel boundary markers rootsAddr (I before ⋆ R) ra before)
        (fun before after =>
          after.regs.X0.toNat = out.code ∧
          after.regs.X1.toBitVec = out.bad ∧
          ∃ head free queue,
            AAPCS64.Ret 0 (arena markers head free keys out.marks queue
              (wordsAt rootsAddr initial ⋆ (I before ⋆ R))) ra before after) entry

/-- The caller can supply such a private region for every return address. -/
def ReturnsWithPrivate (program : Program) [WellFormedLayout program]
    (I : MachineData → Mem 64 → Prop) (keys initial : List W)
    (fuel : W) (out : Output) : Prop :=
  (∀ ra, ∃ boundary markers rootsAddr R cpu,
    Inputs keys initial fuel boundary markers rootsAddr (I cpu ⋆ R) ra cpu) ∧
  ReturnsWithPrivateOnLegalInputs program I keys initial fuel out

variable (provider : Program) [WellFormedLayout (prog provider)] {ρ σ κ : Type}

/-- Decoding the machine output gives the complete sequential Lace result
without a second search. -/
def LaceCall (keys initial : List W) (m : Model ρ σ κ) : Prop :=
  ∀ fuel : W, ∃ out : Output,
    some out.code = checkedTag (m.check fuel.toNat) ∧
    decode m initial.length out = m.check fuel.toNat ∧
    ReturnsOnLegalInputs (prog provider) keys initial fuel out

def LaceCallWithPrivate (I : MachineData → Mem 64 → Prop) (keys initial : List W) (m : Model ρ σ κ) : Prop :=
  ∀ fuel : W, ∃ out : Output,
    some out.code = checkedTag (m.check fuel.toNat) ∧
    decode m initial.length out = m.check fuel.toNat ∧
    ReturnsWithPrivateOnLegalInputs (prog provider) I keys initial fuel out

/-- The only model-specific machine proof is the implementation of each row. -/
theorem implements_lace_with_private {I : MachineData → Mem 64 → Prop}
    {m : Model ρ σ κ} {pack : σ → W} {rows : Rows} {roots : List σ}
    {keys : List W} (valid : Valid keys rows) (member : roots.map pack ⊆ keys)
    (small : (roots.map pack).length < 2^24)
    (impl : ImplementsRows m pack rows roots)
    (model : ∀ t, ProviderWithPrivate (driver provider t) keys rows (I t)) :
    LaceCallWithPrivate provider I keys (roots.map pack) m := by
  intro fuel
  refine ⟨logged rows fuel.toNat (roots.map pack), ?_, decode_logged valid member small impl fuel.toNat,
    logged_outside valid member fuel.toNat, .head _, ?_⟩
  · rw [logged_code, search_tag m pack rows roots impl]
  intro head base ptr R ra t pre
  refine eventually_weaken _ _ _ _ ?_
    (checks_with_private provider (I := I) valid model (roots.map pack) member small fuel head base ptr R ra t pre)
  rintro ⟨u, pc⟩ ⟨hpc, h, n, q, ret, value, bad⟩
  refine ⟨hpc, ?_, bad, h, n, q, ret⟩
  change u.regs.X0.toBitVec.toNat = _
  rw [show u.regs.X0.toBitVec = _ from value, BitVec.toNat_ofNat, logged_code,
    Nat.mod_eq_of_lt (search_bound valid member fuel.toNat)]

/-- A witness of legal inputs rules out an uncallable checker. -/
theorem LaceCallWithPrivate.matchesLace {provider : Program} [WellFormedLayout (prog provider)]
    {I : MachineData → Mem 64 → Prop} {m : Model ρ σ κ} {keys initial : List W}
    (call : LaceCallWithPrivate provider I keys initial m)
    (legal : ∀ fuel ra, ∃ head base ptr R t, Inputs keys initial fuel head base ptr (I t ⋆ R) ra t) :
    MatchesLace m initial.length (ReturnsWithPrivate (prog provider) I keys initial) := by
  apply matchesLace_of_checkedTag
  intro fuel
  obtain ⟨out, tag, eq, ret⟩ := call fuel
  exact ⟨out, ⟨legal fuel, ret⟩, eq, tag⟩

/-- The only model-specific machine proof is the implementation of each row. -/
theorem implements_lace {m : Model ρ σ κ} {pack : σ → W} {rows : Rows} {roots : List σ}
    {keys : List W} (valid : Valid keys rows) (member : roots.map pack ⊆ keys)
    (small : (roots.map pack).length < 2^24)
    (impl : ImplementsRows m pack rows roots)
    (model : ∀ t, Provider (driver provider t) keys rows) :
    LaceCall provider keys (roots.map pack) m := by
  simpa only [LaceCallWithPrivate, LaceCall, ReturnsWithPrivateOnLegalInputs,
    ReturnsOnLegalInputs, emp_sep] using
    implements_lace_with_private provider (I := fun _ => emp) valid member small impl
      (fun t => (model t).withPrivate emp)

/-- A witness of legal inputs rules out an uncallable checker. -/
theorem LaceCall.matchesLace {provider : Program} [WellFormedLayout (prog provider)]
    {m : Model ρ σ κ} {keys initial : List W}
    (call : LaceCall provider keys initial m)
    (legal : ∀ fuel ra, ∃ head base ptr R t, Inputs keys initial fuel head base ptr R ra t) :
    MatchesLace m initial.length (Returns (prog provider) keys initial) := by
  apply matchesLace_of_checkedTag
  intro fuel
  obtain ⟨out, tag, eq, ret⟩ := call fuel
  exact ⟨out, ⟨legal fuel, ret⟩, eq, tag⟩

end GenericLace.Native.Arm64

#print axioms GenericLace.Native.Arm64.implements_lace

#print axioms GenericLace.Native.Arm64.implements_lace_with_private
