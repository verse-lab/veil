module

public import Fifo
public import Link

/-!
A discovery path in the two logs. The fingerprint log retains labels and
indices. The native log stores only the packed parent and the index. The
witnesses in this relation occur exclusively in proofs.
-/

@[expose] public section

namespace GenericLace.Native
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ : Type}

/-- Classify a row which stopped the fail-fast search, in policy order. -/
def issue (r : Row σ κ) : ViolationKind :=
  if !r.violations.isEmpty then .safetyFailure r.violations
  else match r.errors with
  | e :: _ => .assertionFailure e
  | [] => .deadlock

inductive History (m : Model ρ σ κ) (pack : σ → W) (count : Nat)
    (look : LogLookup Nat κ) (marks : Marks) : σ → Prop where
  | init {s : σ} {i : Nat} (index : i < count) (small : count < 2^24)
      (state : (system m).initStates[i]? = some s)
      (entry : look (m.fingerprint.view s) = some (.init i))
      (word : marks (pack s) = .ofNat 64 (count-i)) :
      History m pack count look marks s
  | step {s t : σ} {l : κ} {i : Nat}
      (prev : History m pack count look marks s)
      (nz : pack s ≠ 0) (bound : (pack s).toNat < 2^40) (small : i < 2^24)
      (success : ((system m).tr m.theoryValue s).successes[i]? = some (l,t))
      (entry : look (m.fingerprint.view t) = some (.step (m.fingerprint.view s) l i))
      (word : marks (pack t) = stepWord (pack s) (.ofNat 64 i)) :
      History m pack count look marks t

end GenericLace.Native
