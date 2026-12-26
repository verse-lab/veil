module

public import Expand

@[expose] public section

namespace PaxosNative.Parameters
open GenericLace.Native (W)

/-- A proposal can emit a row only for a fresh ballot with replies from
every member of some quorum. The full Phase 2a checks still run for it. -/
def keepAction (p : Parameters) (keys : List W) (xs : List Row) : Action → Bool
  | .propose b => b != 0 && !existsRequest 2 b xs && p.quorums.any fun q =>
      (keys.zip q).all fun (k, required) => !required || xs.any (reports b k)
  | _ => true

private theorem skipped {p : Parameters} {keys : List W} {xs : List Row}
    (ordered : ∀ c ∈ p.selections, c.map Prod.fst = keys)
    (l : Action) (skip : p.keepAction keys xs l ≠ true) : p.run xs l = [] := by
  cases l with
  | propose b =>
    simp only [run, List.flatMap_eq_nil_iff]
    intro v _ q hq c hc
    rw [candidate, request]
    split
    · rename_i permitted
      split
      · rfl
      rename_i fresh
      have coverage := ((tally_one _ _ _).mp permitted).1
      have zipped : keys.zip q = (pair c q).map fun a => (a.key, a.required) := by
        rw [← ordered c hc, List.zip_eq_zipWith, List.zipWith_map_left, pair, List.map_zipWith]
      exfalso
      apply skip
      simp only [keepAction, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_true]
      refine ⟨⟨(not_or.mp fresh).1, Bool.eq_false_iff.mpr (not_or.mp fresh).2⟩, q, hq, ?_⟩
      rw [zipped, List.all_eq_true, List.forall_mem_map]
      intro a ha
      cases h : a.required with
      | false => rfl
      | true => exact List.any_eq_true.mpr (coverage a ha h).2
    · rfl
  | _ => exact False.elim (skip rfl)

/-- Filtering the labels before expansion preserves the entire output list,
including the order and multiplicity of repeated proposals. -/
theorem expand_filter (p : Parameters) (keys : List W) (xs : List Row) (ls : List Action)
    (ordered : ∀ c ∈ p.selections, c.map Prod.fst = keys) :
    p.expand xs (ls.filter (p.keepAction keys xs)) = p.expand xs ls := by
  unfold expand
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split
    · rw [List.flatMap_cons, ih]
    · rename_i skip
      rw [skipped ordered l skip, List.nil_append, ih]

end PaxosNative.Parameters

namespace PaxosNative
open Veil Paxos

variable {A V Q : Type} {n : Nat} {L C : Type}
  [Ord A] [TSet (PaxosMsg A V n) L]
  [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]
  [Enumeration V] [Enumeration Q] [Enumeration C]
  [∀ (a : A) (q : Q), Decidable (a ∈ q)]
  [Repr A] [Repr V] [Display V] [Display Q] [Display L] [Display C]

def filteredLabels (k : Codec A V) (s : Paxos.State (FieldConcreteType A V Q n L C)) :=
  let keys := (Enumeration.allValues : List A).map k.acc
  let ls := (Enumeration.allValues : List (Label A V Q n L C)).map (encodeAction k s)
  ls.filter ((parameters Q C k).keepAction keys (messages k s))

/-- With the original Paxos domains, the filtered expansion decodes to
exactly the transitions of the Veil model. -/
theorem filtered_expand_eq (k : Codec A V) (s : Paxos.State (FieldConcreteType A V Q n L C))
    (bound : n + 2 ≤ 2^63) (law : FiltersInOrder (PaxosMsg A V n) L) :
    letI : LogSwitch := ⟨false⟩
    let ys := (parameters Q C k).expand (messages k s) (filteredLabels k s)
    (Paxos.enumerableTransitionSystem A V Q n L C {}).tr {} s = ⟨decoded k s ys, []⟩ := by
  dsimp only [filteredLabels]
  rw [Parameters.expand_filter]
  · exact expand_eq k s bound law
  · simp [parameters, Function.comp_def]

end PaxosNative
