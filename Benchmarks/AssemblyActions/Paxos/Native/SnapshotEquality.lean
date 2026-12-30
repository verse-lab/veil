module

public import Payload
public import MapsModel

/-!
The assembly interner compares all snapshot words. A missing map entry
and an explicit default are indistinguishable by reading a map. Paxos
initializes each key and never erases one, so equality of those reads
implies equality of the concrete maps on every reachable state.
-/

@[expose] public section

namespace PaxosNative.Snapshot
open Veil Paxos

variable {A V Q C : Type} {n : Nat}
local notation "M" => PaxosMsg A V n

private theorem message_eq (k : Codec A V) (bound : n + 2 ≤ 2 ^ 63) (m m' : M) :
    encode k m = encode k m' → m = m' := by
  cases m <;> cases m' <;> simp [encode, ballot_eq bound, k.acc_eq, k.val_eq] <;> grind

variable [Ord A] [Ord V] [Std.TransOrd A] [Std.LawfulEqOrd A]
  [Std.TransOrd V] [Std.LawfulEqOrd V]
local notation "L" => OrdList M
local notation "S" => Paxos.State (FieldConcreteType A V Q n L C)

private def Total (s : S) : Prop :=
  ∀ a : A, a ∈ s.maxBal ∧ a ∈ s.maxVBal ∧ a ∈ s.maxVal

omit [Std.LawfulEqOrd A] in
private theorem filled {B : Type} [Inhabited B] (keys : List A) (d : Std.ExtTreeMap A B)
    (v : B) (a : A) (h : a ∈ keys ∨ a ∈ d) :
    a ∈ keys.foldl (fun m k => FinmapLike.insert k v m) d := by
  induction keys generalizing d with
  | nil => simpa using h
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with ha | ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact .inr Std.ExtTreeMap.mem_insert_self
      · exact .inl ha
    · exact .inr (Std.ExtTreeMap.mem_insert.mpr (.inr ha))

private theorem total_ext {B : Type} [Inhabited B] {s t : Std.ExtTreeMap A B}
    (hs : ∀ a, a ∈ s) (ht : ∀ a, a ∈ t) (h : ∀ a, FinmapLike.get s a = FinmapLike.get t a) :
    s = t := by
  apply Std.ExtTreeMap.ext_getElem?
  intro a
  rw [Std.ExtTreeMap.getElem?_eq_some_getD (fallback := default) (hs a),
      Std.ExtTreeMap.getElem?_eq_some_getD (fallback := default) (ht a)]
  exact congrArg some (h a)

variable [DecidableEq A] [DecidableEq V]

private theorem total_initial [Enumeration A] : Total (initial : S) := by
  intro a
  exact ⟨filled _ _ _ a (.inl (Enumeration.complete a)),
    filled _ _ _ a (.inl (Enumeration.complete a)),
    filled _ _ _ a (.inl (Enumeration.complete a))⟩

private theorem Total.next [Inhabited V] (k : Codec A V) {s : S} (h : Total s) (x : Row) :
    Total (successor k s x) := by
  intro a
  obtain ⟨b, p, v⟩ := h a
  unfold successor
  split
  · exact h a
  split
  · exact h a
  split
  · exact ⟨Std.ExtTreeMap.mem_insert.mpr (.inr b), p, v⟩
  · exact ⟨Std.ExtTreeMap.mem_insert.mpr (.inr b), Std.ExtTreeMap.mem_insert.mpr (.inr p),
      Std.ExtTreeMap.mem_insert.mpr (.inr v)⟩

variable [Enumeration A]

private theorem total_equal (k : Codec A V) (bound : n + 2 ≤ 2 ^ 63)
    {s t : S} (hs : Total s) (ht : Total t) :
    pack (slots k s) (messages k s) = pack (slots k t) (messages k t) ↔ s = t := by
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  obtain ⟨ss, ms⟩ := (equal (by simp [slots])).mp h
  have msgs : s.msgs = t.msgs :=
    OrdList.ext ((List.map_inj_right (message_eq k bound)).mp ms)
  have read (a : A) := List.map_inj_left.mp ss a (Enumeration.complete a)
  simp only [acceptor, Slot.mk.injEq, ballot_eq bound, k.val_eq, true_and] at read
  have bal : s.maxBal = t.maxBal :=
    total_ext (fun a => (hs a).1) (fun a => (ht a).1) (fun a => (read a).1)
  have prior : s.maxVBal = t.maxVBal :=
    total_ext (fun a => (hs a).2.1) (fun a => (ht a).2.1) (fun a => (read a).2.1)
  have val : s.maxVal = t.maxVal :=
    total_ext (fun a => (hs a).2.2) (fun a => (ht a).2.2) (fun a => (read a).2.2)
  cases s
  cases t
  exact Paxos.State.mk.injEq .. |>.mpr ⟨msgs, prior, bal, val⟩

variable [Inhabited A] [Inhabited V] [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq C] [Inhabited C] [TSet A C] [Enumeration V] [Enumeration Q] [Enumeration C]
  [∀ (a : A) (q : Q), Decidable (a ∈ q)]
  [Repr A] [Repr V] [Display V] [Display Q] [Display C]
local instance : LogSwitch := ⟨false⟩

private theorem total_reachable (k : Codec A V) (bound : n + 2 ≤ 2 ^ 63)
    {s : S} (hs : (Paxos.enumerableTransitionSystem A V Q n L C {}).reachable s) : Total s := by
  induction hs with
  | init s h =>
    rw [initial_eq, List.mem_singleton] at h
    exact h.symm ▸ total_initial
  | step s t _ h ih =>
    obtain ⟨l, edge⟩ := h
    rw [Transitions.mem_success_iff, expand_eq k s bound (ordList_filter M)] at edge
    obtain ⟨x, _, e⟩ := List.mem_map.mp edge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ih.next k x

/-- Two states reachable in the original Veil model share an assembly
snapshot exactly when the concrete Veil states are equal. -/
theorem reachable_equal (k : Codec A V) (bound : n + 2 ≤ 2 ^ 63)
    {s t : S} (hs : (Paxos.enumerableTransitionSystem A V Q n L C {}).reachable s)
    (ht : (Paxos.enumerableTransitionSystem A V Q n L C {}).reachable t) :
    pack (slots k s) (messages k s) = pack (slots k t) (messages k t) ↔ s = t :=
  total_equal k bound (total_reachable k bound hs) (total_reachable k bound ht)

end PaxosNative.Snapshot
