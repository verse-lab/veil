module

public import Veil.Refinement.Saturation

/-! Interpretation of action labels for executable refinement checks. -/

@[expose] public section
namespace Veil.Refinement

open CSLib

/-- Choose how to compare concrete and abstract actions. The two label types
may differ. In the labelled cases, the first function observes concrete labels
and the second observes abstract labels. Only the resulting events are compared. -/
inductive ActionMap (ConcreteLabel AbstractLabel : Type) where
  /-- Match each concrete action with exactly one abstract action that has the
  same observation. This includes self-loops. Even if the event type has a
  designated silent event `τ`, it must match one `τ` action here.

  Use `.strong id id` for identical labels or `.strong rename id` to translate
  concrete labels into abstract labels. Two observation functions let both
  systems hide arguments that are irrelevant to the comparison. -/
  | strong {Event : Type} [DecidableEq Event]
      (concrete : ConcreteLabel → Event) (abstract : AbstractLabel → Event)
  /-- Match each concrete action against the τ-saturation of the observed
  abstract system. A visible event requires exactly one occurrence of that
  event, with zero or more silent actions before and after it. A concrete
  `τ` may match any finite sequence of silent actions, including the empty
  sequence. In all cases the final states must still be related.

  Ring maps sends to `τ` and receives to a visible event. An abstract receive
  followed by a send can therefore implement one concrete receive. -/
  | weak {Event : Type} [DecidableEq Event] [HasTau Event]
      (concrete : ConcreteLabel → Event) (abstract : AbstractLabel → Event)
  /-- Ignore action labels and allow the abstract state to stay unchanged
  or take one successful action. This is the `[Next]_vars` convention used
  by the Paxos refinement maps. Mapping every action to `τ` with `.weak`
  would also allow paths of two or more abstract actions. -/
  | stuttering

/-- List the abstract states related to each concrete state and specify how
to match actions. The checker checks every listed pair at reachable concrete
states. A functional projection `f` is written `states := fun s => [f s]`. -/
structure RefinementMap (σ τ l k : Type) where
  states : σ → List τ
  actions : ActionMap l k

namespace ActionMap

variable {ρ σ l ε ρ' τ k ε' : Type} {th : ρ} {th' : ρ'}
  (c : Executable ρ σ l ε th) (a : Executable ρ' τ k ε' th')

/-- All three interpretations use CSLib's simulation predicate. Only the
transition systems presented to that predicate change. -/
def Simulates (actions : ActionMap l k) (r : σ → τ → Prop) : Prop :=
  match actions with
  | @ActionMap.strong _ _ _ _ f g => LTS.IsSimulation (c.toRelational.toObservedLTS th f)
      (a.toRelational.toObservedLTS th' g) r
  | @ActionMap.weak _ _ _ _ _ f g => LTS.IsSimulation (c.toRelational.toObservedLTS th f)
      (a.toRelational.toObservedLTS th' g).saturate r
  | .stuttering => LTS.IsSimulation (c.toRelational.stutteringLTS th)
      (a.toRelational.stutteringLTS th') r

/-- Which abstract endpoints implement one native concrete label? -/
def Matches (actions : ActionMap l k) (u : τ) (label : l) (v : τ) : Prop :=
  match actions with
  | @ActionMap.strong _ _ _ _ f g => (a.toRelational.toObservedLTS th' g).Tr u (f label) v
  | @ActionMap.weak _ _ _ _ _ f g => (a.toRelational.toObservedLTS th' g).STr u (f label) v
  | .stuttering => (a.toRelational.stutteringLTS th').Tr u () v

private theorem observed_iff {E : Type} (f : l → E) (target : LTS τ E) (r : σ → τ → Prop) :
    LTS.IsSimulation (c.toRelational.toObservedLTS th f) target r ↔
      ∀ s u, r s u → ∀ e ∈ (c.tr th s).successes, ∃ v, target.Tr u (f e.1) v ∧ r e.2 v := by
  constructor
  · rintro sim s u hr ⟨label,t⟩ ht
    exact sim hr _ t ⟨label, rfl, ht⟩
  · rintro steps s u hr _ t ⟨label, rfl, ht⟩
    exact steps s u hr (label,t) ht

/-- Checking native edges suffices. In the stuttering case, the extra
reflexive steps of the concrete LTS always match by reflexivity. -/
theorem simulates_iff (actions : ActionMap l k) (r : σ → τ → Prop) :
    actions.Simulates c a r ↔ ∀ s u, r s u → ∀ e ∈ (c.tr th s).successes,
      ∃ v, actions.Matches a u e.1 v ∧ r e.2 v := by
  cases actions with
  | @strong _ _ f g => exact observed_iff c f (a.toRelational.toObservedLTS th' g) r
  | @weak _ _ _ f g => exact observed_iff c f (a.toRelational.toObservedLTS th' g).saturate r
  | stuttering =>
    constructor
    · rintro sim s u hr ⟨label,t⟩ ht
      exact sim hr () t (.single ⟨label, ht⟩)
    · intro steps s u hr event t ht
      cases ht with
      | refl => exact ⟨u, .refl, hr⟩
      | single hn =>
        obtain ⟨label, ht⟩ := hn
        exact steps s u hr (label,t) ht

/-- Prepare one membership test per abstract source, shared by all outgoing
concrete edges. A cancelled saturation returns no verdict. -/
def prepare [DecidableEq τ] (actions : ActionMap l k) (u : τ) (cancel : IO.CancelToken) :
    IO (Option {test : l → τ → Bool // ∀ label v, test label v = true ↔ actions.Matches a u label v}) :=
  match actions with
  | @ActionMap.strong _ _ _ _ f g => do
    let out := (a.tr th' u).successes
    return some ⟨fun label v => out.any fun p => g p.1 == f label && p.2 == v, by
      intro label v
      simp only [List.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨b, _, ht, he, rfl⟩
        exact ⟨b, he, ht⟩
      · rintro ⟨b, he, ht⟩
        exact ⟨b, v, ht, he, rfl⟩⟩
  | @ActionMap.weak _ _ _ _ _ f g => do
    let some ⟨out, correct⟩ ← saturatedSuccessors a g u cancel | return none
    return some ⟨fun label v => out.contains (f label,v), by simp [correct, Matches]⟩
  | .stuttering => do
    let out := (a.tr th' u).successes
    return some ⟨fun _ v => u == v || out.any (fun edge => edge.2 == v), by
      intro label v
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Prod.exists, Matches]
      constructor
      · rintro (rfl | ⟨b, _, ht, rfl⟩)
        · exact .refl
        · exact .single ⟨b, ht⟩
      · intro h
        cases h with
        | refl => exact Or.inl rfl
        | single hn =>
          obtain ⟨b, ht⟩ := hn
          exact Or.inr ⟨b, _, ht, rfl⟩⟩

end ActionMap
end Veil.Refinement
