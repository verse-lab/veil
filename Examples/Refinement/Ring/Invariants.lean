module

public import Examples.Refinement.Ring.RingAbs
public import Veil.Refinement.TransitionSystem

/-! Reopen RingAbs, check its induction obligations, and use the published
transition theorems to prove the invariant over all reachable states. -/

set_option veil.smt.trust false
set_option veil.solver "smt"

veil module RingAbs

#check_invariants

end RingAbs

@[expose] public section
open Veil
open scoped RingAbs
open Classical

namespace RingAbs
variable {node : Type} [Inhabited node] [TotalOrder node] [Between node]

local notation "RSInv" => @RingAbs.Invariants (RingAbs.Theory node)
  (RingAbs.State (RingAbs.FieldAbstractType node)) node (Classical.typeDecidableEq node)
  _ _ _ (RingAbs.FieldAbstractType node)

theorem invariants_of_reachable {th : Theory node} {st : State (FieldAbstractType node)}
    (hr : (relationalTransitionSystem node).reachable th st) : RSInv th st := by
  induction hr with
  | init s has hi =>
    have htr := hi
    simp only [relationalTransitionSystem, nextSimp] at htr
    repeat' apply And.intro
    all_goals first
      | exact initializer_single_leader_tr _ _ _ _ th default s ⟨has, trivial⟩ htr
      | exact initializer_leader_greatest_tr _ _ _ _ th default s ⟨has, trivial⟩ htr
      | exact initializer_self_msg_greatest_tr _ _ _ _ th default s ⟨has, trivial⟩ htr
      | exact initializer_drop_smaller_tr _ _ _ _ th default s ⟨has, trivial⟩ htr
  | step s t hr hn ih =>
    have has := (relationalTransitionSystem node).reachable_assumptions _ _ hr
    obtain ⟨label, ht⟩ := hn
    cases label with
    | send a b =>
      simp only [relationalTransitionSystem, Next, NextAct] at ht
      erw [RingAbs.send.ext.derived_eq _ _ node _ a b] at ht
      repeat' apply And.intro
      all_goals first
        | exact send_single_leader_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht
        | exact send_leader_greatest_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht
        | exact send_self_msg_greatest_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht
        | exact send_drop_smaller_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht
    | recv x a b =>
      simp only [relationalTransitionSystem, Next, NextAct] at ht
      erw [RingAbs.recv.ext.derived_eq _ _ node _ x a b] at ht
      repeat' apply And.intro
      all_goals first
        | exact recv_single_leader_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht
        | exact recv_leader_greatest_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht
        | exact recv_self_msg_greatest_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht
        | exact recv_drop_smaller_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht

end RingAbs
