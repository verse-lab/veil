module

public import Lace.Core.Basic

@[expose] public section

namespace Lace

/-! ## The log of a search

The search records, for each fingerprint it sees, how it first reached a state of that
fingerprint (`LogEntry`). The log is read as a function from fingerprints to entries
(`LogLookup`), so nothing here depends on how a search stores it. `LogInvariants` is what the
search guarantees about its log, stated in terms of the representative state `rep x` it explored
for each fingerprint `x` and a depth `dep x` that decreases along parent links (*the search never
stores either; they exist only in the proofs*). None of this assumes `fp.view` to be injective. -/

section Helpers

variable {σ κ σₕ : Type}

/-- What a log records for a fingerprint, if anything. -/
abbrev LogLookup (σₕ κ : Type) := σₕ → Option (LogEntry σₕ κ)

/-- `look` with `x` mapped to `e`. -/
def lookUpdate [BEq σₕ] (look : LogLookup σₕ κ) (x : σₕ) (e : LogEntry σₕ κ) : LogLookup σₕ κ :=
  fun y => if x == y then some e else look y

/-- `rep` with `x` mapped to `s`. -/
def repUpdate [BEq σₕ] (rep : σₕ → Option σ) (x : σₕ) (s : σ) : σₕ → Option σ :=
  fun y => if y == x then some s else rep y

/-- `dep` with `x` mapped to `n`. -/
def depUpdate [BEq σₕ] (dep : σₕ → Nat) (x : σₕ) (n : Nat) : σₕ → Nat :=
  fun y => if y == x then n else dep y

end Helpers

variable {σ κ σₕ ν : Type} [fp : StateFingerprint σ σₕ] (sys : System σ κ ν)

/-- What the search guarantees about its log, given `rep`, the state it explored for each
fingerprint (`none` for fingerprints it has not seen), and `dep`, a depth that decreases from a
state to its parent. Every entry is a true record about these representatives: the parent of a
`step` entry is in the log, nearer to an initial state, and re-executing the recorded transition
from the parent's representative yields the entry's own representative, with the recorded label. -/
structure LogInvariants (look : LogLookup σₕ κ) (rep : σₕ → Option σ) (dep : σₕ → Nat) : Prop where
  rep_fp : ∀ x s, rep x = some s → fp.view s = x
  rep_mem : ∀ x, (rep x).isSome → (look x).isSome
  init_ok : ∀ x i, look x = some (.init i) → ∃ s, rep x = some s ∧ sys.initStates[i]? = some s
  step_ok : ∀ x p l i, look x = some (.step p l i) →
    dep p < dep x ∧
    ∃ sp s, rep p = some sp ∧ rep x = some s ∧ (sys.expand sp).succs[i]? = some (l, s)

/-- Recording a fresh fingerprint `x` as reached from `p`, whose representative `sp` has
`(l, s)` as its `i`-th successor, where `x` is the fingerprint of `s`. -/
theorem LogInvariants.update_step {look : LogLookup σₕ κ} {rep : σₕ → Option σ} {dep : σₕ → Nat}
    (h : LogInvariants sys look rep dep) {x p : σₕ} {l : κ} {i : Nat} {sp s : σ}
    (hx : look x = none) (hrp : rep p = some sp)
    (hi : (sys.expand sp).succs[i]? = some (l, s)) (hfp : fp.view s = x) :
    LogInvariants sys (lookUpdate look x (.step p l i)) (repUpdate rep x s) (depUpdate dep x (dep p + 1)) := by
  rcases h with ⟨rep_fp, rep_mem, init_ok, step_ok⟩
  have hpx : p ≠ x := by grind
  constructor <;> (try unfold lookUpdate) <;> unfold repUpdate <;> (try unfold depUpdate) <;> grind

/-! ### The violation that ends a search -/

/-- The violation that the search ended with, if any, is one of the representative of its
fingerprint. -/
def TerminationSound (rep : σₕ → Option σ) : Option (TerminationReason σₕ ν) → Prop
  | some (.foundViolation x v) => ∃ s, rep x = some s ∧ v ∈ (sys.expand s).violations
  | _ => True

omit fp in
theorem TerminationSound.mono {rep rep' : σₕ → Option σ}
    (hle : ∀ x s, rep x = some s → rep' x = some s) {r : Option (TerminationReason σₕ ν)}
    (h : TerminationSound sys rep r) : TerminationSound sys rep' r := by
  unfold TerminationSound at h ⊢ ; grind

omit fp in
/-- Processing a state ends the search only with a violation of that state. -/
theorem BaseSearchContext.processState_sound {fpSt : σₕ} {curr : σ}
    (ctx : BaseSearchContext σₕ ν) {rep : σₕ → Option σ} (hrep : rep fpSt = some curr)
    (hf : TerminationSound sys rep ctx.finished) :
    TerminationSound sys rep (ctx.processState fpSt (sys.expand curr)).1.finished := by
  unfold BaseSearchContext.processState ; split
  · exact ⟨curr, hrep, by simp [*]⟩
  · exact hf

end Lace
