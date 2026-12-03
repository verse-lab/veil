module

public import Examples.Refinement.Ring.RingConc
public import Examples.Refinement.Ring.RingAbs
public import Veil.Refinement.WeakSimulation

@[expose] public section

/-!
# Refinement proof that `RingConc` satisfies `single_leader`

`RingConc` uses `Nat` node identifiers, a list of elected leaders, and a list of
pending messages. Its safety property `single_leader` bounds the leader list's
length by one. `RingAbs` represents leaders and pending messages as Boolean
relations on an abstract node type.

For a fixed concrete node list `L`, the abstract node type is `{x : Nat // x ∈ L}`.
Its `TotalOrder` compares node identifiers, matching `n ≤ m.payload` in concrete
receives. Its `Between` structure uses positions in `L`, matching the cyclic
successor `nextNode = RingList.next L`.

After proving the invariants of reachable abstract states, this file uses CSLib's
`LTS.IsSimulation` and τ-saturation to transfer `single_leader` to `RingConc`.
Sends are internal and can stutter. Each visible receive matches exactly one
abstract receive, with internal steps allowed before and after it.
-/

/-! ## Abstract invariants -/

section
set_option veil.smt.trust false
set_option veil.solver "smt"

veil module RingAbs

#check_invariants

end RingAbs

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
    simp only [relationalTransitionSystem, nextSimp] at hi
    exact ⟨initializer_single_leader_tr _ _ _ _ th default s ⟨has, trivial⟩ hi,
      initializer_leader_greatest_tr _ _ _ _ th default s ⟨has, trivial⟩ hi,
      initializer_self_msg_greatest_tr _ _ _ _ th default s ⟨has, trivial⟩ hi,
      initializer_drop_smaller_tr _ _ _ _ th default s ⟨has, trivial⟩ hi⟩
  | step s t hr hn ih =>
    have has := (relationalTransitionSystem node).reachable_assumptions _ _ hr
    obtain ⟨label, ht⟩ := hn
    simp only [relationalTransitionSystem, Next, NextAct] at ht
    cases label with
    | send a b =>
      erw [RingAbs.send.ext.derived_eq _ _ node _ a b] at ht
      exact ⟨send_single_leader_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht,
        send_leader_greatest_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht,
        send_self_msg_greatest_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht,
        send_drop_smaller_tr _ _ _ _ a b th s t ⟨has, ih⟩ ht⟩
    | recv x a b =>
      erw [RingAbs.recv.ext.derived_eq _ _ node _ x a b] at ht
      exact ⟨recv_single_leader_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht,
        recv_leader_greatest_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht,
        recv_self_msg_greatest_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht,
        recv_drop_smaller_tr _ _ _ _ x a b th s t ⟨has, ih⟩ ht⟩

end RingAbs

end

open Veil RelationalTransitionSystem
open scoped RingConc RingAbs

namespace RingRef

local notation "ConcreteState" => RingConc.State RingConc.FieldAbstractType
local notation "AbstractState" node:max => RingAbs.State (RingAbs.FieldAbstractType node)

/-! ## Characterizations of the concrete transition system -/

/-- Abbreviation for the concrete (`RingConc`) transition system. -/
noncomputable abbrev CC : RelationalTransitionSystem RingConc.Theory ConcreteState RingConc.Label :=
  RingConc.relationalTransitionSystem

theorem cc_assumptions (th : RingConc.Theory) :
    CC.assumptions th ↔ th.allNodes.Nodup ∧ 1 < th.allNodes.length := Iff.rfl

theorem cc_init (th : RingConc.Theory) (s : ConcreteState) :
    CC.init th s ↔ (⟨[], []⟩ : ConcreteState) = s := Iff.rfl

theorem cc_send (th : RingConc.Theory) (s s' : ConcreteState) :
    CC.tr th s RingConc.Label.send s' ↔
    ∃ n ∈ th.allNodes,
      if (⟨n, n, RingConc.nextNode n th⟩ : RingConc.Message) ∉ s.messages then
        (⟨s.leader, s.messages.insertOrdered ⟨n, n, RingConc.nextNode n th⟩⟩ : ConcreteState) = s'
      else s = s' := by
  simp only [CC, RingConc.relationalTransitionSystem, nextSimp, RingConc.NextAct,
    RingConc.FieldAbstractType, CanonicalField.set]

theorem cc_recv (th : RingConc.Theory) (s s' : ConcreteState) :
    CC.tr th s RingConc.Label.recv s' ↔
    ∃ m ∈ s.messages,
      if m.payload = m.dst ∧ m.dst ∉ s.leader then
        (⟨m.dst :: s.leader, s.messages.erase m⟩ : ConcreteState) = s'
      else if m.dst ≤ m.payload then
        if (⟨m.payload, m.dst, RingConc.nextNode m.dst th⟩ : RingConc.Message) ∉
            s.messages.erase m then
          (⟨s.leader, (s.messages.erase m).insertOrdered
              ⟨m.payload, m.dst, RingConc.nextNode m.dst th⟩⟩ : ConcreteState) = s'
        else (⟨s.leader, s.messages.erase m⟩ : ConcreteState) = s'
      else (⟨s.leader, s.messages.erase m⟩ : ConcreteState) = s' := by
  simp only [CC, RingConc.relationalTransitionSystem, nextSimp, RingConc.NextAct,
    RingConc.FieldAbstractType, CanonicalField.set]

/-! ## Characterizations of the abstract transition system -/

section Abstract

open Classical in
attribute [local instance] Classical.propDecidable

variable {node : Type} [DecidableEq node] [Inhabited node] [TotalOrder node] [Between node]

/-- Abbreviation for the abstract (`RingAbs`) transition system over `node`. -/
noncomputable abbrev CA : RelationalTransitionSystem (RingAbs.Theory node)
    (AbstractState node) (RingAbs.Label node) :=
  RingAbs.relationalTransitionSystem node

omit [DecidableEq node] in
theorem ca_init (th : RingAbs.Theory node) (s : AbstractState node) :
    (CA (node := node)).init th s ↔
      (⟨fun _ => false, fun _ _ => false⟩ : AbstractState node) = s := Iff.rfl

theorem ca_send (th : RingAbs.Theory node) (s s' : AbstractState node) (a b : node) :
    (CA (node := node)).tr th s (RingAbs.Label.send a b) s' ↔
      (∀ Z : node, a ≠ b ∧ (Z ≠ a ∧ Z ≠ b → Between.btw a b Z)) ∧
      (⟨s.leader, fun x y => if a = x ∧ b = y then true else s.pending x y⟩ : AbstractState node) = s' := by
  cases Subsingleton.elim ‹DecidableEq node› (Classical.typeDecidableEq node)
  simp only [CA, RingAbs.relationalTransitionSystem, RingAbs.Next, RingAbs.NextAct]
  erw [RingAbs.send.ext.derived_eq _ _ node _ a b]
  simp only [nextSimp, RingAbs.State.Label.toCodomain, CanonicalField.set,
    IsSubStateOf.getFrom, IsSubStateOf.setIn]
  all_goals simp +instances only [Veil.Util.neutralizeDecidableInst]

theorem ca_recv (th : RingAbs.Theory node) (s s' : AbstractState node) (sender a b : node) :
    (CA (node := node)).tr th s (RingAbs.Label.recv sender a b) s' ↔
      (∀ Z : node, a ≠ b ∧ (Z ≠ a ∧ Z ≠ b → Between.btw a b Z)) ∧
      s.pending sender a = true ∧
      (if sender = a then
          (⟨fun x => if a = x then true else s.leader x,
            fun x y => if sender = x ∧ a = y then false else s.pending x y⟩ : AbstractState node) = s'
        else if TotalOrder.le a sender then
          (⟨s.leader, fun x y =>
              if sender = x ∧ b = y then true
              else if sender = x ∧ a = y then false else s.pending x y⟩ : AbstractState node) = s'
        else
          (⟨s.leader, fun x y => if sender = x ∧ a = y then false else s.pending x y⟩ :
            AbstractState node) = s') := by
  cases Subsingleton.elim ‹DecidableEq node› (Classical.typeDecidableEq node)
  simp only [CA, RingAbs.relationalTransitionSystem, RingAbs.Next, RingAbs.NextAct]
  erw [RingAbs.recv.ext.derived_eq _ _ node _ sender a b]
  simp only [nextSimp, RingAbs.State.Label.toCodomain, CanonicalField.set,
    IsSubStateOf.getFrom, IsSubStateOf.setIn]
  all_goals simp +instances only [Veil.Util.neutralizeDecidableInst]

end Abstract

/-! ## The concrete node type and its order structures

For a fixed background theory `allNodes = L`, the abstract node type is the
subtype of `Nat` consisting of members of `L`. -/

/-- Nodes are the members of the concrete `allNodes` list. -/
abbrev RNode (L : List Nat) := {x : Nat // x ∈ L}

/-- The position of a node in `L` gives its rank for the ring (`Between`) order. -/
abbrev RNode.rank {L : List Nat} (x : RNode L) : Nat := L.idxOf x.val

theorem RNode.rank_lt {L : List Nat} (x : RNode L) : x.rank < L.length :=
  List.idxOf_lt_length_of_mem x.property

/-- `rank` is injective: distinct members of `L` sit at distinct positions. -/
theorem RNode.rank_injective {L : List Nat} {x y : RNode L} (h : x.rank = y.rank) : x = y := by
  apply Subtype.ext
  change L.idxOf x.val = L.idxOf y.val at h
  rw [← List.getElem_idxOf x.rank_lt, ← List.getElem_idxOf y.rank_lt]
  congr 1

/-- The abstract `TotalOrder` on nodes orders them by their `Nat` value — matching
the concrete comparison `n ≤ m.payload`. -/
instance RNode.instTotalOrder (L : List Nat) : TotalOrder (RNode L) :=
  total_order_by_inj_on_nat (fun x => x.val) (fun _ _ h => Subtype.ext h)

theorem RNode.le_iff {L : List Nat} (x y : RNode L) :
    TotalOrder.le x y ↔ x.val ≤ y.val := Iff.rfl

/-- The abstract `Between` (ring topology) orders nodes by their position in `L` —
matching the concrete successor function `nextNode = RingList.next L`. -/
instance RNode.instBetween (L : List Nat) : Between (RNode L) :=
  ordered_ring (RNode L) RNode.rank (fun _ _ hne h => hne (RNode.rank_injective h))

theorem RNode.btw_iff {L : List Nat} (a b c : RNode L) :
    Between.btw a b c ↔
      (a.rank < b.rank ∧ b.rank < c.rank) ∨
      (c.rank < a.rank ∧ a.rank < b.rank) ∨
      (b.rank < c.rank ∧ c.rank < a.rank) := Iff.rfl

/-! ### Connecting `nextNode` to the ring order -/

/-- For a member `n` of the theory's node list, `nextNode` is the cyclic
list successor `RingList.next`. -/
theorem nextNode_eq_next {th : RingConc.Theory} {n : Nat} (hn : n ∈ th.allNodes) :
    RingConc.nextNode n th = RingList.next th.allNodes n hn := by
  simp only [RingConc.nextNode, instIsSubReaderOfRefl.readFrom_id]
  exact dite_eq_left hn

private theorem nextNode_mem {th : RingConc.Theory} {n : Nat} (hn : n ∈ th.allNodes) :
    RingConc.nextNode n th ∈ th.allNodes := by
  rw [nextNode_eq_next hn]
  exact RingList.next_mem _ _ _

/-- The rank of the cyclic successor is the cyclic successor of the rank. -/
theorem RNode.rank_next {L : List Nat} (hnodup : L.Nodup) (n : Nat) (hn : n ∈ L)
    (hmem : RingList.next L n hn ∈ L) :
    RNode.rank (⟨RingList.next L n hn, hmem⟩ : RNode L) = (L.idxOf n + 1) % L.length :=
  List.Nodup.idxOf_getElem hnodup _ _

-- A bounded position either advances by one or wraps to the start.
private theorem succ_mod_eq {len i : Nat} (hi : i < len) :
    (i + 1) % len = if i + 1 = len then 0 else i + 1 := by
  split
  · rename_i h
    rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Pure arithmetic core of the `isNext` fact: with all ranks in `[0, len)`, the
successor rank `(ra + 1) % len`, and `rZ` distinct from both, `Z` lies between. -/
theorem btw_of_succ {len ra rb rZ : Nat} (hlen : 1 < len) (hra : ra < len) (hrZ : rZ < len)
    (hrb : rb = (ra + 1) % len) (hZa : rZ ≠ ra) (hZb : rZ ≠ rb) :
    (ra < rb ∧ rb < rZ) ∨ (rZ < ra ∧ ra < rb) ∨ (rb < rZ ∧ rZ < ra) := by
  rw [succ_mod_eq hra] at hrb
  split at hrb <;> omega

/-- The successor rank differs from the rank, hence the node differs from its
successor. -/
theorem rank_ne_succ {len ra : Nat} (hlen : 1 < len) (hra : ra < len) :
    (ra + 1) % len ≠ ra := by
  rw [succ_mod_eq hra]
  split <;> omega

/-- The cyclic successor map `a ↦ (a + 1) % len` is injective on `[0, len)`. -/
theorem succ_mod_inj {len a b : Nat} (ha : a < len) (hb : b < len)
    (h : (a + 1) % len = (b + 1) % len) : a = b := by
  rw [succ_mod_eq ha, succ_mod_eq hb] at h
  split at h <;> split at h <;> omega

/-- `isNext` holds for cyclic list successors in the ring order. -/
theorem isNext_next {L : List Nat} (hnodup : L.Nodup) (hlen : 1 < L.length)
    (n : Nat) (hn : n ∈ L) (hnn : RingList.next L n hn ∈ L) (Z : RNode L) :
    (⟨n, hn⟩ : RNode L) ≠ ⟨RingList.next L n hn, hnn⟩ ∧
      (Z ≠ ⟨n, hn⟩ ∧ Z ≠ ⟨RingList.next L n hn, hnn⟩ →
        Between.btw (⟨n, hn⟩ : RNode L) ⟨RingList.next L n hn, hnn⟩ Z) := by
  let a : RNode L := ⟨n, hn⟩
  let b : RNode L := ⟨RingList.next L n hn, hnn⟩
  have hb : b.rank = (a.rank + 1) % L.length := RNode.rank_next hnodup n hn hnn
  change a ≠ b ∧ (Z ≠ a ∧ Z ≠ b → Between.btw a b Z)
  constructor
  · intro heq
    have := congrArg RNode.rank heq.symm
    exact rank_ne_succ hlen a.rank_lt (hb.symm.trans this)
  · rintro ⟨hZa, hZb⟩
    rw [RNode.btw_iff]
    exact btw_of_succ hlen a.rank_lt Z.rank_lt hb
      (fun h => hZa (RNode.rank_injective h)) (fun h => hZb (RNode.rank_injective h))

/-- `isNext` holds between a node and its `nextNode` successor. -/
theorem isNext_nextNode {th : RingConc.Theory} (hnodup : th.allNodes.Nodup)
    (hlen : 1 < th.allNodes.length) (n : Nat) (hn : n ∈ th.allNodes)
    (hnn : RingConc.nextNode n th ∈ th.allNodes) (Z : RNode th.allNodes) :
    (⟨n, hn⟩ : RNode th.allNodes) ≠ ⟨RingConc.nextNode n th, hnn⟩ ∧
      (Z ≠ ⟨n, hn⟩ ∧ Z ≠ ⟨RingConc.nextNode n th, hnn⟩ →
        Between.btw (⟨n, hn⟩ : RNode th.allNodes) ⟨RingConc.nextNode n th, hnn⟩ Z) := by
  have heq : (⟨RingConc.nextNode n th, hnn⟩ : RNode th.allNodes)
      = ⟨RingList.next th.allNodes n hn, RingList.next_mem _ _ _⟩ := Subtype.ext (nextNode_eq_next hn)
  rw [heq]
  exact isNext_next hnodup hlen n hn _ Z

/-- `nextNode` is injective on the node list (the ring successor is a bijection). -/
theorem nextNode_inj {th : RingConc.Theory} (hnodup : th.allNodes.Nodup)
    {x y : Nat} (hx : x ∈ th.allNodes) (hy : y ∈ th.allNodes)
    (h : RingConc.nextNode x th = RingConc.nextNode y th) : x = y := by
  simp only [nextNode_eq_next hx, nextNode_eq_next hy, RingList.next, hnodup.getElem_inj] at h
  have hidx := succ_mod_inj (List.idxOf_lt_length_of_mem hx) (List.idxOf_lt_length_of_mem hy) h
  exact congrArg Subtype.val (RNode.rank_injective (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hidx)

/-- `RNode L` is inhabited whenever `L` is nonempty. -/
instance RNode.instInhabited (L : List Nat) [NeZero L.length] : Inhabited (RNode L) :=
  ⟨⟨L[0]'(Nat.pos_of_ne_zero (NeZero.ne L.length)), List.getElem_mem _⟩⟩

/-! ## The refinement relation -/

/-- The refinement relation gluing a concrete state to an abstract one (over a
fixed theory `th`).  It records:

* leader correspondence: the abstract `leader` predicate is the membership
  predicate of the concrete `leader` list;
* pending correspondence: the abstract `pending` relation holds exactly when a
  matching concrete message exists;
* concrete well-formedness invariants strong enough to be inductive and to
  recover `single_leader`.
-/
def rel (th : RingConc.Theory) (sc : ConcreteState) (sa : AbstractState (RNode th.allNodes)) : Prop :=
  (∀ x : RNode th.allNodes, sa.leader x = true ↔ x.val ∈ sc.leader) ∧
  (∀ s d : RNode th.allNodes, sa.pending s d = true ↔
      ∃ m ∈ sc.messages, m.payload = s.val ∧ m.dst = d.val) ∧
  sc.leader.Nodup ∧
  (∀ y ∈ sc.leader, y ∈ th.allNodes) ∧
  sc.messages.Nodup ∧
  (∀ m ∈ sc.messages, m.src ∈ th.allNodes ∧ m.payload ∈ th.allNodes ∧
      m.dst = RingConc.nextNode m.src th)

/-- Under well-formedness, a message is determined by its `(payload, dst)` pair. -/
theorem msg_unique {th : RingConc.Theory} (hnodup : th.allNodes.Nodup)
    {ms : List RingConc.Message}
    (hwf : ∀ m ∈ ms, m.src ∈ th.allNodes ∧ m.payload ∈ th.allNodes ∧
      m.dst = RingConc.nextNode m.src th)
    {m1 m2 : RingConc.Message} (h1 : m1 ∈ ms) (h2 : m2 ∈ ms)
    (hp : m1.payload = m2.payload) (hd : m1.dst = m2.dst) : m1 = m2 := by
  obtain ⟨hs1, _, hd1⟩ := hwf m1 h1
  obtain ⟨hs2, _, hd2⟩ := hwf m2 h2
  have hsrc := nextNode_inj hnodup hs1 hs2 (hd1.symm.trans (hd.trans hd2))
  cases m1
  cases m2
  simp_all

/-! ### List utilities for `insertOrdered` -/

theorem perm_insertOrdered {α : Type} [Ord α] (x : α) (l : List α) :
    List.Perm (l.insertOrdered x) (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    unfold List.insertOrdered
    split
    · exact .refl _
    · exact (ih.cons a).trans (.swap ..)

theorem mem_insertOrdered {α : Type} [Ord α] (x y : α) (l : List α) :
    y ∈ l.insertOrdered x ↔ y = x ∨ y ∈ l :=
  (perm_insertOrdered x l).mem_iff.trans List.mem_cons

theorem nodup_insertOrdered {α : Type} [Ord α] (x : α) (l : List α) :
    (l.insertOrdered x).Nodup ↔ (x :: l).Nodup :=
  (perm_insertOrdered x l).nodup_iff

/-! ### Preserving the refinement relation under state updates -/

/-- The guarded insertion in `sendToNext` preserves the leaders and adds exactly
one membership alternative to the message pool, even when the message already exists. -/
private theorem sendToNext_spec {leaders : List Nat} {messages : List RingConc.Message}
    {msg : RingConc.Message} {sc' : ConcreteState} (hnodup : messages.Nodup)
    (htr : if msg ∉ messages then (⟨leaders, messages.insertOrdered msg⟩ : ConcreteState) = sc'
      else (⟨leaders, messages⟩ : ConcreteState) = sc') :
    sc'.leader = leaders ∧ sc'.messages.Nodup ∧
      ∀ m, m ∈ sc'.messages ↔ m = msg ∨ m ∈ messages := by
  split at htr
  · rename_i hnew
    subst sc'
    exact ⟨rfl, (nodup_insertOrdered ..).mpr (List.nodup_cons.mpr ⟨hnew, hnodup⟩),
      fun m => mem_insertOrdered msg m messages⟩
  · rename_i hnotNew
    subst sc'
    have hin := Decidable.of_not_not hnotNew
    exact ⟨rfl, hnodup, fun m => (or_iff_right_of_imp (fun h : m = msg => h ▸ hin)).symm⟩

/-- Adding a node to the concrete list sets its abstract leader flag. -/
private theorem rel_addLeader {th : RingConc.Theory} {sc : ConcreteState}
    {sa : AbstractState (RNode th.allNodes)} (hrel : rel th sc sa)
    {a : RNode th.allNodes} (hnl : a.val ∉ sc.leader) :
    rel th ⟨a.val :: sc.leader, sc.messages⟩
      ⟨fun x => if a = x then true else sa.leader x, sa.pending⟩ := by
  obtain ⟨hLead, hPend, hLNodup, hLsub, hMNodup, hMwf⟩ := hrel
  refine ⟨fun x => ?_, hPend, List.nodup_cons.mpr ⟨hnl, hLNodup⟩, ?_, hMNodup, hMwf⟩
  · simp [hLead x, Subtype.ext_iff]
    exact or_congr_left eq_comm
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact a.property
    · exact hLsub y hy

/-- Erasing a well-formed message clears exactly its `(payload, dst)` entry. -/
private theorem rel_erase {th : RingConc.Theory} {sc : ConcreteState}
    {sa : AbstractState (RNode th.allNodes)} (hrel : rel th sc sa) (hnodup : th.allNodes.Nodup)
    {m : RingConc.Message} (hm : m ∈ sc.messages)
    {sender dest : RNode th.allNodes} (hs : sender.val = m.payload) (hd : dest.val = m.dst) :
    rel th ⟨sc.leader, sc.messages.erase m⟩
      ⟨sa.leader, fun x y => if sender = x ∧ dest = y then false else sa.pending x y⟩ := by
  obtain ⟨hLead, hPend, hLNodup, hLsub, hMNodup, hMwf⟩ := hrel
  refine ⟨hLead, ?_, hLNodup, hLsub, hMNodup.erase m,
    fun other hin => hMwf other (List.mem_of_mem_erase hin)⟩
  intro x y
  have herase : (∃ other ∈ sc.messages.erase m, other.payload = x.val ∧ other.dst = y.val) ↔
      (∃ other ∈ sc.messages, other.payload = x.val ∧ other.dst = y.val) ∧
        ¬(m.payload = x.val ∧ m.dst = y.val) := by
    simp only [hMNodup.mem_erase_iff]
    constructor
    · rintro ⟨other, ⟨hne, hin⟩, hp, hd⟩
      exact ⟨⟨other, hin, hp, hd⟩, fun ⟨hmp, hmd⟩ =>
        hne (msg_unique hnodup hMwf hin hm (hp.trans hmp.symm) (hd.trans hmd.symm))⟩
    · rintro ⟨⟨other, hin, hp, hdest⟩, hne⟩
      refine ⟨other, ⟨?_, hin⟩, hp, hdest⟩
      rintro rfl
      exact hne ⟨hp, hdest⟩
  dsimp only
  rw [herase, ← hs, ← hd, ← hPend x y]
  by_cases h : sender.val = x.val ∧ dest.val = y.val <;> simp [Subtype.ext_iff, h]

/-- Sending a well-formed message sets its abstract `(payload, dst)` entry. -/
private theorem rel_insertMsg {th : RingConc.Theory} {sc sc' : ConcreteState}
    {sa : AbstractState (RNode th.allNodes)} (hrel : rel th sc sa)
    (sender src dest : RNode th.allNodes) (hdst : dest.val = RingConc.nextNode src.val th)
    (htr : let msg : RingConc.Message := ⟨sender.val, src.val, dest.val⟩
      if msg ∉ sc.messages then (⟨sc.leader, sc.messages.insertOrdered msg⟩ : ConcreteState) = sc'
      else sc = sc') :
    rel th sc' ⟨sa.leader, fun x y => if sender = x ∧ dest = y then true else sa.pending x y⟩ := by
  obtain ⟨hLead, hPend, hLNodup, hLsub, hMNodup, hMwf⟩ := hrel
  obtain ⟨hL, hnd, hmem⟩ := sendToNext_spec (msg := ⟨sender.val, src.val, dest.val⟩) hMNodup htr
  refine ⟨fun x => (hLead x).trans (by rw [hL]), ?_, hL ▸ hLNodup, hL ▸ hLsub, hnd, ?_⟩
  · intro x y
    simp [hmem, or_and_right, exists_or, hPend x y, Subtype.ext_iff]
  · intro m hm
    rcases (hmem m).mp hm with rfl | hm
    · exact ⟨src.property, sender.property, hdst⟩
    · exact hMwf m hm

/-! ## The CSLib simulation -/

theorem ca_assumptions_true {node : Type} [DecidableEq node] [Inhabited node]
    [TotalOrder node] [Between node] (th : RingAbs.Theory node) :
    (CA (node := node)).assumptions th := trivial

/-- Observations intentionally hide sends and expose receives. -/
inductive Observation where
  | τ
  | receive
  deriving DecidableEq

instance : Veil.CSLib.HasTau Observation := ⟨.τ⟩

def observeConcrete : RingConc.Label → Observation
  | .send => .τ
  | .recv => .receive

def observeAbstract {node : Type} : RingAbs.Label node → Observation
  | .send .. => .τ
  | .recv .. => .receive

noncomputable def concreteLTS (th : RingConc.Theory) :=
  CC.toObservedLTS th observeConcrete

noncomputable def abstractLTS (th : RingConc.Theory) [NeZero th.allNodes.length] :=
  (CA (node := RNode th.allNodes)).toObservedLTS ⟨⟩ observeAbstract

/-- The initial concrete and abstract states satisfy the refinement relation. -/
theorem initially_related (th : RingConc.Theory) [NeZero th.allNodes.length]
    (sc : ConcreteState) (hinit : CC.init th sc) :
    ∃ sa, (CA (node := RNode th.allNodes)).init ⟨⟩ sa ∧ rel th sc sa := by
  obtain rfl := (cc_init th sc).mp hinit
  exact ⟨⟨fun _ => false, fun _ _ => false⟩, (ca_init ..).mpr rfl, by simp [rel]⟩

/-- Each concrete send matches an internal abstract send, which is idempotent
when the token is already pending. Each visible receive matches one abstract
receive, possibly followed by an internal send. -/
theorem sim (th : RingConc.Theory) (hnodup : th.allNodes.Nodup)
    (hlen : 1 < th.allNodes.length) [NeZero th.allNodes.length] :
    Veil.CSLib.LTS.IsSimulation (concreteLTS th) (abstractLTS th).saturate (rel th) := by
  intro sc sa hrel event sc' htr
  obtain ⟨label, rfl, htr⟩ := htr
  change ∃ sa', (abstractLTS th).STr sa (observeConcrete label) sa' ∧ rel th sc' sa'
  cases label with
  | send =>
    obtain ⟨n, hn, htr⟩ := (cc_send ..).mp htr
    let a : RNode th.allNodes := ⟨n, hn⟩
    let b : RNode th.allNodes := ⟨RingConc.nextNode n th, nextNode_mem hn⟩
    refine ⟨_, .single ⟨.send a b, rfl, ?_⟩, rel_insertMsg hrel a a b rfl htr⟩
    exact (ca_send ..).mpr ⟨isNext_nextNode hnodup hlen n hn _, rfl⟩
  | recv =>
    obtain ⟨m, hm, htr⟩ := (cc_recv ..).mp htr
    have ⟨hLead, hPend, _, _, _, hMessages⟩ := hrel
    obtain ⟨hsrc, hpay, hdst⟩ := hMessages m hm
    have hmem : m.dst ∈ th.allNodes := hdst ▸ nextNode_mem hsrc
    let sender : RNode th.allNodes := ⟨m.payload, hpay⟩
    let a : RNode th.allNodes := ⟨m.dst, hmem⟩
    let b : RNode th.allNodes := ⟨RingConc.nextNode m.dst th, nextNode_mem hmem⟩
    have hpend : sa.pending sender a = true := (hPend sender a).mpr ⟨m, hm, rfl, rfl⟩
    have hnext := isNext_nextNode hnodup hlen m.dst hmem (nextNode_mem hmem)
    have herase := rel_erase hrel hnodup hm (sender := sender) (dest := a) rfl rfl
    have hrecv := fun {sa'} hupdate =>
      show (abstractLTS th).Tr sa .receive sa' from
        ⟨.recv sender a b, rfl, (ca_recv ..).mpr ⟨hnext, hpend, hupdate⟩⟩
    split at htr
    · -- The node elects itself for the first time.
      rename_i helect
      subst sc'
      refine ⟨_, .single (hrecv ?_), rel_addLeader herase (a := a) helect.2⟩
      rw [ite_eq_left (Subtype.ext helect.1 : sender = a)]
    · rename_i hnoElect
      split at htr
      · -- The receiver forwards after erasing the incoming message.
        rename_i hle
        refine ⟨_, ?_, rel_insertMsg herase sender a b rfl htr⟩
        by_cases heq : sender = a
        · -- An existing leader receives its own token. The matching receive keeps it
          -- elected, then an internal send re-emits the token as in the concrete step.
          have hleader : sa.leader a = true := (hLead a).mpr (by
            by_contra hn
            exact hnoElect ⟨congrArg Subtype.val heq, hn⟩)
          have hkeep : (fun x => if a = x then true else sa.leader x) = sa.leader := by
            funext x
            by_cases hx : a = x
            · subst x
              simp [hleader]
            · simp [hx]
          exact .tr .refl (hrecv (by rw [ite_eq_left heq, hkeep]))
            (.single ⟨.send sender b, rfl, (ca_send ..).mpr ⟨heq ▸ hnext, rfl⟩⟩)
        · refine .single (hrecv ?_)
          rw [ite_eq_right heq, ite_eq_left (show TotalOrder.le a sender from hle)]
      · -- The receiver drops the smaller token.
        rename_i hnle
        subst sc'
        refine ⟨_, .single (hrecv ?_), herase⟩
        have hne : sender ≠ a := fun h => hnle (Nat.le_of_eq (congrArg Subtype.val h).symm)
        rw [ite_eq_right hne, ite_eq_right (show ¬TotalOrder.le a sender from hnle)]

/-! ## Transporting the abstract safety property to the concrete system -/

/-- A `Nodup` list all of whose elements are equal has length at most one. -/
theorem length_le_one {α : Type} {l : List α} (hnd : l.Nodup)
    (hp : ∀ a ∈ l, ∀ b ∈ l, a = b) : l.length ≤ 1 := by
  match l with
  | [] | [_] => simp
  | a :: b :: _ =>
    have : a = b := hp a (by simp) b (by simp)
    simp_all

/-- **Main theorem.**  Every reachable state of the concrete `RingConc`
specification has at most one leader — its safety property `single_leader`,
established here purely by refinement to `RingAbs`. -/
theorem single_leader_holds :
    CC.isInvariant (fun _th st => st.leader.length ≤ 1) := by
  intro th st hreach
  have ⟨hnodup, hlen⟩ := (cc_assumptions th).mp (CC.reachable_assumptions th st hreach)
  haveI : NeZero th.allNodes.length := ⟨by omega⟩
  refine invariant_of_weakSimulation
    (abstract := CA (node := RNode th.allNodes)) (thAbstract := ⟨⟩)
    (pConcrete := fun st => st.leader.length ≤ 1)
    (fun _ => ca_assumptions_true _)
    (fun sc _ hi => initially_related th sc hi)
    (fun _ => sim th hnodup hlen)
    (fun _ hr => (RingAbs.invariants_of_reachable hr).1) ?_ hreach
  rintro sc sa ⟨hLead, _, hLNodup, hLsub, _, _⟩ hsingle
  refine length_le_one hLNodup fun x hx y hy => ?_
  exact congrArg Subtype.val
    (hsingle ⟨x, hLsub x hx⟩ ⟨y, hLsub y hy⟩ ⟨(hLead _).mpr hx, (hLead _).mpr hy⟩)

/-- The same result, phrased against the safety predicate `RingConc.single_leader`
*generated* by `RingConc.lean`'s `safety [single_leader] leader.length ≤ 1` declaration.
The generated predicate is definitionally `st.leader.length ≤ 1`, so this follows
directly from `single_leader_holds`. -/
theorem single_leader_safety :
    CC.isInvariant (fun th st =>
      RingConc.single_leader
        (ρ := RingConc.Theory) (σ := ConcreteState)
        (χ := RingConc.FieldAbstractType)
        (χ_rep := RingConc.instAbstractFieldRepresentation)
        (χ_rep_lawful := RingConc.instLawfulAbstractFieldRepresentation) th st) :=
  single_leader_holds

end RingRef

-- Exercise the exported proof, including the obligations it uses transitively.
run_cmd do
  let axioms ← Lean.collectAxioms `RingRef.single_leader_safety
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in RingRef.single_leader_safety: {ax}"
