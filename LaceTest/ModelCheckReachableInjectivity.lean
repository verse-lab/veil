module

public import Lace

/-! Reachable-state injectivity suffices even when an unreachable state shares
the initial state's fingerprint. Seen fingerprints must retain reachable
representatives without implying that every state with that fingerprint is reachable. -/

open Lace

namespace ModelCheckReachableInjectivity

inductive State where
  | initial | successor | unreachable
  deriving DecidableEq

instance fingerprint : StateFingerprint State Bool where
  beq := BEq.beq
  rfl := BEq.rfl
  eq_of_beq := LawfulBEq.eq_of_beq
  hash_eq := LawfulHashable.hash_eq
  view
    | .successor => true
    | _ => false

def sys : System State Unit Empty where
  initStates := [.initial]
  expand
    | .initial => ⟨[((), .successor)], []⟩
    | _ => ⟨[], []⟩

theorem reachable_ne_unreachable {s : State} (h : sys.reachable s) :
    s ≠ .unreachable := by
  induction h with
  | init s hs => simp [sys] at hs; subst s; decide
  | step u v _ hn _ =>
    cases u <;> simp [sys] at hn
    subst v; decide

theorem injective_on_reachable : Lace.Function.InjectiveOn fingerprint.view sys.reachable := by
  intro a ha b hb heq
  have ha' := reachable_ne_unreachable ha
  have hb' := reachable_ne_unreachable hb
  cases a <;> cases b <;> simp_all

example : ¬ Function.Injective fingerprint.view := by
  intro h
  have := h (a₁ := .initial) (a₂ := .unreachable) rfl
  contradiction

abbrev Stats := LabelHashMap Unit

def initial : SequentialSearchContext State Unit Bool Empty Stats :=
  SequentialSearchContext.initial sys

example : SequentialSearchContextInvariants sys .none initial :=
  (SequentialSearchContext.initial_invs sys).1

-- The unreachable state has a seen fingerprint, but is still unreachable.
example : fingerprint.view State.unreachable ∈ initial.log := by
  exact (SequentialSearchContext.initial_invs (T := Stats) sys).1.init_states_included
    .initial (by simp [sys])

example : ¬ sys.reachable .unreachable := fun h => reachable_ne_unreachable h rfl

example {sctx : SequentialSearchContext State Unit Bool Empty Stats}
    (h_invs : SequentialSearchContextInvariants sys .none sctx)
    (h_finished : sctx.base.finished = some .normal) :
    ∀ s, sys.reachable s → fingerprint.view s ∈ sctx.log :=
  SequentialSearchContext.bfs_completeness sys h_invs h_finished injective_on_reachable

example {Shard : Type} [Membership Bool Shard] {numShards : PosUSize}
    {mctx : MapReduceSearchContextMain State Unit Bool Empty Stats Shard numShards}
    (h_invs : MapReduceSearchContextMainInvariants sys mctx)
    (h_finished : mctx.base.finished = some .normal) :
    ∀ s, sys.reachable s → fingerprint.view s ∈ mctx.globalSeen :=
  MapReduceSearchContextMainInvariants.bfs_completeness h_invs h_finished injective_on_reachable

end ModelCheckReachableInjectivity
