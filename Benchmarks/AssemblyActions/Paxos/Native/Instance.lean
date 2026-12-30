module

public import InsertModel
public import ConsistentModel

/-!
Numerical domains supplied to the Paxos assembly. Their order matters for
nondeterministic choices and transition indices, including duplicate edges.
-/

@[expose] public section

namespace PaxosNative.Runtime
open Veil Paxos GenericLace.Native

abbrev Messages (a v n : Nat) := OrdList (PaxosMsg (Fin a) (Fin v) n)

abbrev Theory (a v n : Nat) :=
  Paxos.Theory (Fin a) (Fin v) (MinQuorum (Fin a)) n (Messages a v n) (OrdList (Fin a))

abbrev State (a v n : Nat) :=
  Paxos.State (FieldConcreteType (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (Messages a v n) (OrdList (Fin a)))

abbrev Label (a v n : Nat) :=
  Paxos.Label (Fin a) (Fin v) (MinQuorum (Fin a)) n (Messages a v n) (OrdList (Fin a))

theorem intersection (a v n : Nat) [NeZero a] [NeZero v] :
    quorum_intersection ({} : Theory a v n) :=
  fun q r => MinQuorum.quorum_intersection q r

/-- All subsets are indexed in increasing order of their membership mask.
Only minimal majorities are retained in the quorum list. -/
def masks (a : Nat) := List.range (2 ^ a)
def majorities (a : Nat) :=
  (masks a).filter fun m => (List.range a).countP (Nat.testBit m) == a / 2 + 1

def bits (a m : Nat) := (List.range a).map (Nat.testBit m)

def entries (a m : Nat) :=
  (List.range a).map fun i => (BitVec.ofNat 64 i, Nat.testBit m i)

/-- Independent domains of values, quorums and acceptor sets. -/
def domains (a v : Nat) : Parameters :=
  ⟨a, (List.range v).map fun i => BitVec.ofNat 64 (i+1),
    (majorities a).map (bits a), (masks a).map (entries a)⟩

def labels (n : Nat) (ss : List Slot) : List Action :=
  let ballots := (List.range (n+2)).map (BitVec.ofNat 64)
  ballots.map .prepare ++ ss.map (.respond 1) ++
    ballots.map .propose ++ ss.map (.respond 2)

private theorem map_finRange {X : Type} (a : Nat) (f : Nat → X) :
    (List.finRange a).map (fun i => f i.val) = (List.range a).map f := by
  apply List.ext_getElem <;> simp

private theorem sublists_snoc {X : Type} (xs : List X) (x : X) :
    (xs ++ [x]).sublists = xs.sublists ++ xs.sublists.map (· ++ [x]) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, List.sublists, List.foldr_cons] at ih ⊢
    rw [ih, List.flatMap_append, List.flatMap_map, List.map_flatMap]
    rfl

private theorem sublists_map {X Y : Type} (xs : List X) (f : X → Y) :
    (xs.map f).sublists = xs.sublists.map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.sublists, List.foldr_cons] at ih ⊢
    rw [ih, List.flatMap_map, List.map_flatMap]
    rfl

private def selected (a m : Nat) :=
  (List.finRange a).filter (fun i => Nat.testBit m i.val)

/-- Appending the last acceptor doubles the sublist enumeration. In the
second half precisely the new high bit is set in each mask. -/
private theorem selections (a : Nat) :
    (List.finRange a).sublists = (masks a).map (selected a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    unfold masks at ih ⊢
    rw [List.finRange_succ_last, sublists_snoc, sublists_map, ih,
      Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append]
    simp only [List.map_map, Function.comp_def]
    congr 1
    · apply List.map_congr_left
      intro m h
      simp only [selected, List.finRange_succ_last, List.filter_append, List.filter_map,
        Function.comp_def, Fin.val_castSucc, List.filter_cons, Fin.val_last,
        Nat.testBit_lt_two_pow (List.mem_range.mp h)]
      simp
    · apply List.map_congr_left
      intro m h
      simp only [selected, List.finRange_succ_last, List.filter_append, List.filter_map,
        Function.comp_def, Fin.val_castSucc, List.filter_cons, Fin.val_last,
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (List.mem_range.mp h)]
      simp
      apply congrArg (List.map Fin.castSucc)
      apply List.filter_congr
      intro i _
      exact (Nat.testBit_two_pow_add_gt i.isLt m).symm

private theorem sorted_finRange (a : Nat) :
    (OrdList.ofList (List.finRange a)).val = List.finRange a := by
  have p : (List.finRange a).Pairwise OrdList.cmpLt :=
    (List.pairwise_lt_finRange a).imp fun {i j} h => by
      change compare i.val j.val = .lt
      exact Nat.compare_eq_lt.mpr h
  obtain ⟨s,h⟩ := OrdList.ofList.inner_spec (List.finRange a)
  exact (OrdList.mem_contains_then_is_sublist _ _ s p (fun x => (h x).mp)).eq_of_length_le
    (OrdList.mem_contains_then_is_sublist _ _ p s (fun x => (h x).mpr)).length_le

private theorem ordList_values (a : Nat) :
    (Enumeration.allValues : List (OrdList (Fin a))).map (·.val) =
      (masks a).map (selected a) := by
  let l := OrdList.ofList (List.finRange a)
  change l.sublists.map (·.val) = _
  rw [show l.sublists.map (·.val) = l.val.sublists from List.attachWith_map_subtype_val _]
  rw [sorted_finRange, selections]

private theorem selected_entries (a : Nat) :
    (Enumeration.allValues : List (OrdList (Fin a))).map
      (fun c => (List.finRange a).map fun i => (BitVec.ofNat 64 i.val, TSet.contains i c)) =
      (masks a).map (entries a) := by
  let g := fun l : List (Fin a) => (List.finRange a).map fun i =>
    (BitVec.ofNat 64 i.val, decide (i ∈ l))
  trans ((Enumeration.allValues : List (OrdList (Fin a))).map (·.val)).map g
  · rw [List.map_map]
    apply List.map_congr_left
    intro c _
    apply List.map_congr_left
    intro i _
    apply congrArg (Prod.mk _)
    apply Bool.eq_iff_iff.mpr
    rw [TSet.toList_contains_iff, decide_eq_true_iff]
    rfl
  · rw [ordList_values, List.map_map]
    apply List.map_congr_left
    intro m _
    rw [entries, ← map_finRange]
    apply List.map_congr_left
    intro i _
    simp [selected]

/-- Unlike `OrdList`, `MinQuorum` uses the subset bit vector directly. -/
private theorem quorum_masks (a : Nat) :
    (Enumeration.allValues : List (MinQuorum (Fin a))).map (fun q => q.val.bits.toNat) =
      majorities a := by
  have asList : (Enumeration.allValues : List (MinQuorum (Fin a))) =
      ((List.finRange (2^a)).map fun i => BitVecAsFinset.mk (α := Fin a) (BitVec.ofFin i)).filterMap
        (fun s => if h : s.card = a / 2 + 1 then some ⟨s,h⟩ else none) := by
    change List.filterMap _ (List.map _ (List.map _ _)) = _
    rw [List.map_map]
    rfl
  rw [asList, List.map_filterMap, List.filterMap_map]
  unfold majorities masks
  rw [← List.filterMap_eq_filter]
  have fin : (List.range (2^a)) = (List.finRange (2^a)).map Fin.val := by
    simp
  rw [fin, List.filterMap_map]
  apply congrArg (fun f => List.filterMap f (List.finRange (2^a)))
  funext i
  have hc : (BitVecAsFinset.mk (α := Fin a) (BitVec.ofFin i)).card =
      (List.range a).countP i.val.testBit := BitVec.popCount_eq_countP (BitVec.ofFin i)
  simp only [Function.comp_apply, Option.guard, beq_iff_eq, ← hc]
  by_cases hm : (BitVecAsFinset.mk (α := Fin a) (BitVec.ofFin i)).card = a/2+1
  · rw [dite_eq_left hm, ite_eq_left hm]; rfl
  · rw [dite_eq_right hm, ite_eq_right hm]; rfl

private theorem quorum_bit {a : Nat} (q : MinQuorum (Fin a)) (i : Fin a) :
    decide (i ∈ q) = q.val.bits.toNat.testBit i.val := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, BitVecAsFinset.mem_val, BitVecAsFinset.mem_iff_getLsbD]
  rfl

variable (a v : Nat) [NeZero a] [NeZero v]
  (ha : a ≤ 2 ^ 63) (hv : v < 2 ^ 63)

omit [NeZero v] in
theorem majorities_nonempty : (majorities a).length > 0 := by
  rw [← quorum_masks, List.length_map]
  exact List.length_pos_of_mem (Enumeration.complete (default : MinQuorum (Fin a)))

theorem keysOnly_eq :
    keysOnly (finCodec a v ha hv) =
      (List.range a).map fun i => Slot.mk (BitVec.ofNat 64 i) 0 0 0 :=
  map_finRange a (fun i => Slot.mk (BitVec.ofNat 64 i) 0 0 0)

theorem slot_count (n : Nat) (s : State a v n) :
    (slots (finCodec a v ha hv) s).length = a := by
  rw [slots, List.length_map]
  exact List.length_finRange

theorem members_eq :
    members (MinQuorum (Fin a)) (finCodec a v ha hv) =
      (majorities a).map (entries a) := by
  rw [← quorum_masks, List.map_map]
  apply List.map_congr_left
  intro q _
  rw [Function.comp_apply, entries, ← map_finRange]
  apply List.map_congr_left
  intro i _
  exact congrArg (Prod.mk _) (quorum_bit q i)

theorem parameters_eq :
    parameters (MinQuorum (Fin a)) (OrdList (Fin a)) (finCodec a v ha hv) =
      domains a v := by
  simp only [parameters, domains]
  congr 1
  · exact List.length_finRange
  · exact map_finRange v (fun i => BitVec.ofNat 64 (i+1))
  · rw [← quorum_masks, List.map_map]
    apply List.map_congr_left
    intro q _
    rw [Function.comp_apply, bits, ← map_finRange]
    apply List.map_congr_left
    intro i _
    exact quorum_bit q i
  · exact selected_entries a

theorem labels_eq (n : Nat) (s : State a v n) :
    (Enumeration.allValues : List (Label a v n)).map (encodeAction (finCodec a v ha hv) s) =
      labels n (slots (finCodec a v ha hv) s) := by
  have labs : (Enumeration.allValues : List (Label a v n)) =
      ((List.finRange (n+2)).map .Phase1a ++ (List.finRange a).map .Phase1b ++
       (List.finRange (n+2)).map .Phase2a ++ (List.finRange a).map .Phase2b) := by
    change List.map _ (_ ++ List.map _ (_ ++ List.map _ (_ ++ _))) = _
    simp only [List.map_append, List.map_map, List.append_assoc]
    rfl
  rw [labs, labels, ← map_finRange]
  simp only [slots, List.map_append, List.map_map]
  rfl

omit [NeZero a] [NeZero v] in
theorem capacity_eq (n : Nat) (ss : List Slot) (m : Nat) :
    (domains a v).capacity m (labels n ss) = (n+2) +
      (n+2)*v*2^a*(majorities a).length + 2*ss.length*m := by
  simp [Parameters.capacity, Parameters.bound, labels, domains, masks, Function.comp_def,
    List.map_const', List.sum_replicate_nat]
  rw [Nat.mul_assoc 2, Nat.two_mul]
  ac_rfl

/-- Buffer sizes in the benchmark are functions of the three parameters.
The message bound counts the four constructors, including ballot zero,
every possible previous ballot and the optional value in a promise. -/
def messageBound (a v n : Nat) : Nat :=
  (n+2) * (1 + v + a*v + a*(n+2)*(v+1))

def rowBound (a v n : Nat) : Nat :=
  (n+2) + 2*a*messageBound a v n + (n+2)*v*2^a*(majorities a).length

theorem messages_le (n : Nat) (s : State a v n) :
    (messages (finCodec a v ha hv) s).length ≤ messageBound a v n := by
  have count : (Enumeration.allValues : List (PaxosMsg (Fin a) (Fin v) n)).length =
      messageBound a v n := by
    simp [Enumeration.allValues, BallotTy, List.length_flatMap, List.map_const',
      List.sum_replicate_nat, messageBound]
    rw [Nat.mul_add (n+2) (1+v+a*v), Nat.mul_add (n+2) (1+v), Nat.mul_add (n+2) 1, Nat.mul_one]
    ac_rfl
  rw [messages, List.length_map, ← count]
  have nodup : (s.msgs : Messages a v n).val.Nodup := by
    apply (s.msgs : Messages a v n).property.imp
    intro i j h e
    subst j
    simp [OrdList.cmpLt] at h
  exact nodup.length_le_of_subset (fun {_} _ => Enumeration.complete _)

theorem capacity_le (n : Nat) (s : State a v n) :
    (domains a v).capacity (messages (finCodec a v ha hv) s).length
      (labels n (slots (finCodec a v ha hv) s)) ≤ rowBound a v n := by
  rw [capacity_eq, slot_count, rowBound, Nat.add_right_comm]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (messages_le a v ha hv n s)) _) _

/-- The transition system generated for Paxos at the runtime parameters. -/
abbrev model (n : Nat) :=
  letI : LogSwitch := ⟨false⟩
  Paxos.enumerableTransitionSystem (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (Messages a v n) (OrdList (Fin a)) {}

/-- The generic proof enumerates acceptors to decide quorum coverage in
Phase 2a. A concrete Fin instantiation uses Lean's own finite quantifier. -/
abbrev genericModel (n : Nat) :=
  letI : LogSwitch := ⟨false⟩
  Paxos.enumerableTransitionSystem (Fin a) (Fin v) (MinQuorum (Fin a)) n
    (Messages a v n) (OrdList (Fin a)) {}
    (Phase2a_dec_0 := fun _ _ => instDecidableForallOfEnumerationOfDecidablePred)

private theorem congr_decision {α β : Type} [Subsingleton α] {f : α → β}
    {x y : α} : f x = f y := congrArg f (Subsingleton.elim _ _)

/-- A decision procedure for a fixed proposition is unique. This is the
only difference between the two instantiations of the generated model. -/
theorem model_eq (n : Nat) : model a v n = genericModel a v n := by
  dsimp only [model, genericModel]
  exact congr_decision

/-- The mask and label loops give the entire generated transition list
in the same order, including repeated transitions. -/
theorem expand_eq (n : Nat) (s : State a v n) (bound : n + 2 ≤ 2 ^ 63) :
    let k := finCodec a v ha hv
    let ys := (domains a v).expand (messages k s) (labels n (slots k s))
    (model a v n).tr {} s = ⟨decoded k s ys, []⟩ := by
  dsimp only
  rw [model_eq, ← parameters_eq a v ha hv, ← labels_eq a v ha hv n s]
  exact PaxosNative.expand_eq (finCodec a v ha hv) s bound (ordList_filter _)

include ha hv in
theorem transitions_le (n : Nat) (s : State a v n) (bound : n + 2 ≤ 2 ^ 63) :
    ((model a v n).tr {} s).successes.length ≤ rowBound a v n := by
  rw [expand_eq a v ha hv n s bound]
  simp only [decoded, List.length_map]
  exact Nat.le_trans (Parameters.expand_le ..) (capacity_le a v ha hv n s)

end PaxosNative.Runtime
