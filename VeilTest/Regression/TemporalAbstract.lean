module

public import Veil

/-! `prove_temporal_by (abstract)` proves a temporal property for the module's abstract state.
There, `unveil_temporal` and `veil_solve_temporal` unfold every declaration instead of
narrowing (`Veil.Liveness.elabUnveilTemporal`). -/

/-! ## Action atoms

A disjunction of action atoms as a premise, implications in a conjunction, and negated
action atoms over two steps. A premise that is a step of some action makes `NextStep`
redundant, and it is dropped. -/

veil module TemporalAbstractActionAtoms

individual count : Nat

#gen_state

after_init { count := 0 }

action reset { count := 0 }
action setOne { count := 1 }
action setBit (b : Bool) { count := if b then 1 else 0 }

temporal (only := verify) [disjunction] (⟨reset⟩ ∨ ⟨setOne⟩) → ◯ ⌜ count ≤ 1 ⌝
temporal (only := verify) [disjunctionUnveiled] (⟨reset⟩ ∨ ⟨setOne⟩) → ◯ ⌜ count ≤ 1 ⌝
temporal (only := verify) [conjunction]
  (⟨reset⟩ → ◯ ⌜ count = 0 ⌝) ∧ (⟨setOne⟩ → ◯ ⌜ count = 1 ⌝)
temporal (only := verify) [twoSteps] (¬ ⟨setBit⟩ ∧ ◯ ¬ ⟨setBit⟩) → ◯ ◯ ⌜ count ≤ 1 ⌝

#gen_spec

prove_temporal_by (abstract) [disjunction]
  tclear hInit hInv
  veil_solve_temporal

/--
trace: th : Theory
hass : True
s s' : State FieldAbstractType
h : 0 = s'.count ∨ 1 = s'.count
⊢ s'.count ≤ 1
-/
#guard_msgs in
prove_temporal_by (abstract) [disjunctionUnveiled]
  tclear hInit hInv
  unveil_temporal
  trace_state
  grind

prove_temporal_by (abstract) [conjunction]
  tclear hInit hNext hInv
  veil_solve_temporal

prove_temporal_by (abstract) [twoSteps]
  tclear hInit hInv
  veil_solve_temporal

end TemporalAbstractActionAtoms

/-! ## `Decidable` instances

The unveiled goal keeps the instances of the property, so that a lemma stated with the
usual instances applies. -/

private theorem ite_le_self {α : Type} [DecidableEq α] (i j : α) (n : Nat) :
    (if i = j then n else 0) ≤ n := by
  split <;> simp

veil module TemporalAbstractInstances

enum proc = {Proc0, Proc1}
individual count : Nat

#gen_state

after_init { count := 0 }

action tick { count := count + 1 }

temporal (only := verify) [instanceChoice]
  ∀ i : proc, ⌜ (if i = Proc0 then count else 0) ≤ count ⌝

#gen_spec

/--
trace: proc : Type
proc_dec_eq : DecidableEq proc
proc_inhabited : Inhabited proc
proc_Enum : proc_EnumClass proc
th : Theory proc
hass : True
i : proc
s : State (FieldAbstractType proc)
⊢ (if i = Proc0 then s.count else 0) ≤ s.count
-/
#guard_msgs in
prove_temporal_by (abstract) [instanceChoice]
  tclear hInit hNext hInv
  tintro i
  unveil_temporal
  trace_state
  exact ite_le_self _ _ _

end TemporalAbstractInstances

/-! ## A WF1 proof

`Examples/Liveness/TLA/Consensus.lean`, with plain field predicates in the proof and
kernel-checked SMT. -/

veil module TemporalAbstractConsensus

open Lentil

type value
relation chosen : value → Bool

#gen_state

after_init { chosen V := false }

ghost relation noneChosen := ∀ v, ¬ chosen v
ghost relation someChosen := ∃ v, chosen v

action choose {
  require noneChosen
  let v ← pick value
  chosen v := true
}

action stutter { pure () }

safety [agreement] chosen V1 ∧ chosen V2 → V1 = V2

set_option veil.smt.trust false

#gen_spec

temporal (only := verify) [success] 𝒲ℱ choose → ◇ ⌜ someChosen ⌝

prove_temporal_by (abstract) [success]
  tclear hInv
  tintro hwf
  tsuffices hleadsto :
      ⌜fun (st : State (FieldAbstractType value)) => ∀ v, ¬ st.chosen v⌝ ↝
      ⌜fun (st : State (FieldAbstractType value)) => ∃ v, st.chosen v⌝ by
    tunfold leads_to at hleadsto
    thave himp := always_weaken hleadsto
    tapply himp
    tclear *- hInit
    veil_solve_temporal
  tclear hInit
  trevert hNext hwf ; trewrite [← Lentil.and_imp]
  tapply wf1_original
  tsplit_ands
  all_goals tmonotone ; veil_solve_temporal

/--
info: 'TemporalAbstractConsensus.success._abstract_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms success._abstract_proof

end TemporalAbstractConsensus

/-! ## Ghosts, theory fields, assumptions and enabledness

Ghost relations (one with a parameter) and a ghost function in a property, a theory field,
an assumption that the proof needs, an invariant, and `Enabled` of an action whose
parameter is left open. -/

veil module TemporalAbstractDeclarations

type node
immutable individual leader : node
immutable individual floor : Nat
individual count : Nat
relation voted : node → Bool

#gen_state

assumption [floorPositive] floor ≥ 1

after_init { count := floor; voted N := false }

ghost relation atLeast (k : Nat) := count ≥ k
ghost relation leaderVoted := voted leader
ghost function total : Nat := count + 1

action vote (n : node) {
  require n = leader
  voted n := true
  count := count + 1
}

action idle { pure () }

invariant [countAboveFloor] count ≥ floor

temporal (only := verify) [voteEffect] ⟨vote⟩ → ◯ ⌜ total ≥ 3 ∧ atLeast 2 ∧ leaderVoted ⌝
temporal (only := verify) [startsPositive] ⌜ count ≥ 1 ⌝
temporal (only := verify) [voteEnabled] Enabled vote

#gen_spec

prove_temporal_by (abstract) [voteEffect]
  tclear hInit hNext
  veil_solve_temporal

prove_temporal_by (abstract) [startsPositive]
  tclear hNext hInv
  veil_solve_temporal

prove_temporal_by (abstract) [voteEnabled]
  tclear hInit hNext hInv
  veil_solve_temporal

end TemporalAbstractDeclarations

/-! ## Modules without `tr_abstract`

Reading a ghost function after updating its field, and picking a value whose type depends
on the state, defeat the generation of `tr_abstract`, which narrowing needs; the abstract
route does not use it. -/

veil module TemporalAbstractNoTrAbstract

individual x : Nat
individual bound : Nat

#gen_state

after_init { x := 0; bound := 0 }

ghost function doubled := x + x

/-- warning: unable to generate wp_local_eq for bump.ext -/
#guard_msgs (warning, substring := true) in
action bump {
  x := x + 1
  x := doubled
}

/-- warning: unable to generate wp_local_eq for shrink.ext -/
#guard_msgs (warning, substring := true) in
action shrink {
  let some n ← pick (Option { n : Nat // n < bound })
    | bound := 0
  bound := n.val
}

temporal (only := verify) [bumpEven] ⟨bump⟩ → ◯ ⌜ x % 2 = 0 ⌝
temporal (only := verify) [shrinkSmaller] ⌜ bound = 5 ⌝ ∧ ⟨shrink⟩ → ◯ ⌜ bound < 5 ⌝

/-- warning: unable to prove Next.tr_abstract -/
#guard_msgs (warning, substring := true) in
#gen_spec

prove_temporal_by (abstract) [bumpEven]
  tclear hInit hNext hInv
  unveil_temporal
  omega

prove_temporal_by (abstract) [shrinkSmaller]
  tclear hInit hNext hInv
  unveil_temporal
  -- The weakest precondition of a `match` on the picked value is left to the proof
  rcases w with _ | ⟨n, hn⟩ <;> veil_simp only [wpSimp] at h_1 <;> grind

end TemporalAbstractNoTrAbstract

/-! ## An individual of a sort

With `veil.smt.trust false`, narrowing gives the solver this field with the type
`CanonicalField [] node`, which it cannot translate. -/

veil module TemporalAbstractSortIndividual

type node
individual last : node
relation seen : node → Bool

#gen_state

after_init { seen N := false }

action visit (n : node) {
  seen n := true
  last := n
}

temporal (only := verify) [visitSeen] ∀ n : node, ⟨visit n⟩ → ◯ ⌜ seen n ∧ last = n ⌝

set_option veil.smt.trust false

#gen_spec

prove_temporal_by (abstract) [visitSeen]
  tclear hInit hNext hInv
  tintro n
  veil_solve_temporal

end TemporalAbstractSortIndividual
