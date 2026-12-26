module

public import Engine
public import Contract

/-!
A compositional proof target for a linked Kraken program. The caller specifies
the buffer formats, entry points and bounds. Model code can use arbitrary
instructions. All three calls refer to the same program and calling convention.
-/

@[expose] public section

namespace GenericLace
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ : Type}

/-- What the host needs for trace replay. There is no queue or action table in
the output, and a log is specified by lookup, independently of storage. -/
inductive Report (σ κ : Type) [StateFingerprint σ Nat] where
  | rejected (names : List Lean.Name)
  | unfinished
  | finished (base : BaseSearchContext σ κ Nat) (look : LogLookup Nat κ) (distinctCount : Nat)

def Engine.report {T : Type → Type} [fp : StateFingerprint σ Nat] [LabelTable κ T]
    (policy : List EarlyTerminationCondition) (api : Callbacks σ κ) (fuel : Nat) : Report σ κ :=
  let names := (api.initial ()).assumptions
  if !names.isEmpty then .rejected names else
    let ctx := Engine.run (T := T) policy api fuel
    if ctx.base.finished.isSome then
      .finished ctx.base (@logLookup κ Nat fp.toBEq fp.toHashable ctx.log) ctx.log.size
    else .unfinished

variable (m : Model ρ σ κ)

/-- Replay is independent of the implementation, the fuel and the expected
answer. Ill-founded or inconsistent discovery logs cannot produce a result. -/
def Replays (r : @Report σ κ m.fingerprint) (answer : m.Result) : Prop :=
  letI := m.fingerprint
  match r with
  | .rejected names => answer = some (.foundViolation default (.assumptionFailure names) none {})
  | .unfinished => answer = none
  | .finished base look distinctCount =>
    ∃ (sound : ∃ rep dep, LogInvariants (system m) look rep dep ∧
        base.ViolationTerminationSound (system m) m.params rep)
      (done : base.finished.isSome),
      answer = some (searchResult (system m)
        (fun _ => (m.picks ()).restrictByStateConstraints m.params m.theoryValue)
        m.params base look distinctCount sound done)

theorem replay_iff {api : Callbacks σ κ} (h : Correct m api) (fuel : Nat) (answer : m.Result) :
    Replays m (@Engine.report σ κ m.table m.fingerprint m.labels
      m.params.earlyTerminationConditions api fuel) answer ↔ answer = m.check fuel := by
  letI := m.fingerprint
  letI := m.labels
  rw [← check_eq m api h]
  unfold check Engine.report
  dsimp only
  split
  · rfl
  · split
    · rename_i done
      simp only [Replays]
      constructor
      · rintro ⟨_, _, eq⟩
        exact eq
      · intro eq
        obtain ⟨rep, dep, inv⟩ := (ActionCodegen.Search.run_invs
          (fp := m.fingerprint) (T := m.table) (system m) m.params fuel).2
        rw [← run_eq m h] at inv
        exact ⟨⟨rep, dep, inv.log_invs, inv.toViolationTerminationSound⟩, done, eq⟩
    · rfl

/-- A native core may call expand only on the closed domain of its provider. -/
structure Closed (api : Callbacks σ κ) (domain : σ → Prop) : Prop where
  roots : ∀ s ∈ (api.initial ()).states, domain s
  step : ∀ s, domain s → ∀ l t, (l, t) ∈ (api.expand s).successes → domain t

theorem Correct.closed {api : Callbacks σ κ} (h : Correct m api) :
    Closed api (system m).reachable := by
  constructor
  · rw [h.initial]
    exact fun s hs => .init s hs
  · intro s hs l t ht
    rw [h.expand s hs] at ht
    exact .step s t hs ⟨l, ht⟩

namespace Binary

structure Interface (σ κ : Type) where
  initEntry : String
  initIO : Buffer Unit (Initial σ)
  expandEntry : String
  expandIO : Buffer σ (Row σ κ)

def restrict {α β : Type} (io : Buffer α β) (domain : α → Prop) : Buffer (Subtype domain) β :=
  { io with argument := fun x => io.argument x.val, prepare := fun x => io.prepare x.val }

variable (cpu : Target) (ports : Interface σ κ) (program : cpu.Program)

/-- The only two Kraken call specifications required of a model provider.
The preconditions must be satisfiable and calls must preserve the frame. -/
def ImplementsCallbacks (api : Callbacks σ κ) (domain : σ → Prop) : Prop :=
  cpu.computesInMemory ports.initEntry ports.initIO api.initial program ∧
  cpu.computesInMemory ports.expandEntry (restrict ports.expandIO domain)
    (fun s => api.expand s.val) program

/-- This is an open machine-code proof obligation. An engine proof should
establish it for each linking of the same engine text with compatible code.
It mentions no Veil model, transition system or model compiler. -/
def ImplementsEngine {T : Type → Type} [fp : StateFingerprint σ Nat] [LabelTable κ T]
    (policy : List EarlyTerminationCondition) (io : Buffer Word (Report σ κ)) : Prop :=
  ∀ (api : Callbacks σ κ) (domain : σ → Prop), Closed api domain →
    ImplementsCallbacks cpu ports program api domain →
    cpu.computesInMemory "lace" io (fun fuel =>
      Engine.report (T := T) policy api fuel.toNat) program

/-- Once the generic engine proof and the two model calls are supplied,
replaying the returned report yields exactly the bounded Lace answer. -/
theorem link (io : Buffer Word (@Report σ κ m.fingerprint))
    (core : @ImplementsEngine σ κ cpu ports program m.table m.fingerprint m.labels
      m.params.earlyTerminationConditions io)
    {api : Callbacks σ κ} (spec : Correct m api)
    (calls : ImplementsCallbacks cpu ports program api (system m).reachable) :
    ∃ out : Word → @Report σ κ m.fingerprint,
      cpu.computesInMemory "lace" io out program ∧
      ∀ fuel answer, Replays m (out fuel) answer ↔ answer = m.check fuel.toNat :=
  ⟨_, core api _ (spec.closed m) calls, fun fuel => replay_iff m spec fuel.toNat⟩

end Binary
end GenericLace

#print axioms GenericLace.replay_iff
#print axioms GenericLace.Binary.link
