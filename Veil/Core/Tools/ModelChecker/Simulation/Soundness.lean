module

public import Veil.Core.Tools.ModelChecker.Simulation.Path

public section

namespace Veil.ModelChecker.Simulation

variable {ρ σ κ : Type} {th : ρ}
  (sys : EnumerableTransitionSystem ρ (List ρ) σ (List σ) Int κ (Transitions κ Int σ) th)
  (params : SearchParameters ρ σ)

/-- What a reported result guarantees. As for `#model_check` (`Lace.ResultSound`), a violation comes
with a trace that is valid in the system and ends at a state with that violation;
`reachable_and_exhibitsViolation` says what this means. Failed assumptions are those that the
theory violates.

NOTE: Membership in `violations` makes this guarantee independent of list order.
`simulateOnceLoop` implements the reporting priority. It considers deadlock only when the current
state's `failures` list is empty. -/
@[expose] def ReportedViolationSound : Option (SimulationResult σ κ) → Prop
  | some (.foundViolation v t) =>
    t.isValid (toLace sys params) ∧ v ∈ ((toLace sys params).expand t.lastState).violations
  | some (.assumptionFailure violates) => params.violatedAssumptions th = violates ∧ violates ≠ []
  | some .cancelled | none => True

theorem simulateOnceLoop_sound {t : Lace.Trace σ κ} (ht : t.isValid (toLace sys params))
    (stepsLeft depth : Nat) (gen : StdGen) :
    ReportedViolationSound sys params
      ((simulateOnceLoop sys params th stepsLeft t.lastState t depth).run gen).1.1 := by
  induction stepsLeft generalizing t depth gen with
  | zero => rw [simulateOnceLoop] ; trivial
  | succ n ih =>
    rw [simulateOnceLoop] ; split
    · rename_i hf
      exact ⟨ht, (mem_violationsOf_iff sys params).mpr (by simp [ExhibitsViolation, hf])⟩
    · split
      · rename_i hs ; split
        · rename_i hterm
          exact ⟨ht, (mem_violationsOf_iff sys params).mpr ⟨hs, by simpa using hterm⟩⟩
        · trivial
      · rename_i hd tl hs
        cases hp : randNat gen 0 tl.length with | mk idx gen' =>
        have hlt : idx < (hd :: tl).length := by simpa [hp] using randNat_lt_length (hd :: tl) (by simp) gen
        cases hsel : (hd :: tl)[idx] with | mk l s =>
        have ht' : (t.step idx l s).isValid (toLace sys params) :=
          ⟨ht, by simp only [Lace.System.succs_eq_of_list, toLace, hs, List.getElem?_eq_getElem hlt, hsel]⟩
        cases hv : violatedInvariantNames params th s with
        | nil => simpa [hp, hsel, hv, Lace.Trace.lastState] using ih ht' (depth + 1) gen'
        | cons =>
          simp [hp, hsel, hv]
          exact ⟨ht', (mem_violationsOf_iff sys params).mpr ⟨hv, by simp⟩⟩

theorem simulateOnce_sound (maxSteps : Nat) (gen : StdGen) :
    ReportedViolationSound sys params ((simulateOnce sys params th maxSteps).run gen).1.1 := by
  rw [simulateOnce] ; split
  · trivial
  · rename_i hd tl hs
    cases hp : randNat gen 0 tl.length with | mk idx gen' =>
    have hlt : idx < (hd :: tl).length := by simpa [hp] using randNat_lt_length (hd :: tl) (by simp) gen
    have ht : (Lace.Trace.init idx (hd :: tl)[idx]).isValid (toLace sys params) := by
      simp only [Lace.Trace.isValid, toLace, hs, List.getElem?_eq_getElem hlt]
    cases hv : violatedInvariantNames params th (hd :: tl)[idx] with
    | nil => simpa [hp, hv, Lace.Trace.lastState] using simulateOnceLoop_sound sys params ht maxSteps 0 gen'
    | cons =>
      simp [hp, hv]
      exact ⟨ht, (mem_violationsOf_iff sys params).mpr ⟨hv, by simp⟩⟩

/-- Any violation reported by a single indexed random trace is sound. -/
theorem simulateTraceAtIndex_sound (cfg : SimulateConfig) (traceIndex : Nat) :
    ReportedViolationSound sys params (simulateTraceAtIndex sys params th cfg traceIndex).1 :=
  simulateOnce_sound sys params cfg.maxSteps (mkStdGen (cfg.seed + traceIndex))

end Veil.ModelChecker.Simulation
