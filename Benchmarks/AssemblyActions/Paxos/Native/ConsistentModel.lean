module

public import Consistent
public import MapsModel

@[expose] public section

namespace PaxosNative
open Veil Paxos PaxosResponder GenericLace.Native Agreement

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]
  [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]
  [Enumeration Q] [∀ (a : A) (q : Q), Decidable (a ∈ q)]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "S" => Paxos.State (FieldConcreteType A V Q n L C)
local notation "R" => Theory A V Q n L C

def members (Q : Type) [Membership A Q] [Enumeration Q]
    [∀ (a : A) (q : Q), Decidable (a ∈ q)] (k : Codec A V) :=
  (Enumeration.allValues : List Q).map fun q =>
    (Enumeration.allValues : List A).map fun a => (k.acc a,decide (a ∈ q))

private theorem voted_iff (k : Codec A V) (s : S) (a i : A) (b : B) (v : V)
    (bound : n + 2 ≤ 2 ^ 63) :
    voted (messages k s) (encode k (.phase2b i b v : M)) (k.acc a) = true ↔
      TSet.contains (.phase2b a b v : M) (s.msgs : L) = true := by
  rw [voted,List.any_eq_true,TSet.toList_contains_iff]
  constructor
  · rintro ⟨x,hx,yes⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    cases m <;> simp [supports,encode,k.acc_eq,k.val_eq,ballot_eq bound] at yes
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := yes
    exact hm
  · intro hm
    exact ⟨_,List.mem_map.mpr ⟨_, hm,rfl⟩,by simp [supports,encode]⟩

private theorem accepted_iff (k : Codec A V) (s : S) (i : A) (b : B) (v : V)
    (bound : n + 2 ≤ 2 ^ 63) :
    accepted (messages k s) (members Q k) (encode k (.phase2b i b v : M)) = true ↔
      ∃ q : Q, ∀ a : A, a ∈ q → TSet.contains (.phase2b a b v : M) (s.msgs : L) = true := by
  have impl (p q : Prop) : (¬ p ∨ q) ↔ (p → q) := by grind
  simp [accepted,members,Agreement.covers,Enumeration.complete,voted_iff k s _ i b v bound,impl]

theorem elected_iff (k : Codec A V) (s : S) (w : W)
    (bound : n + 2 ≤ 2 ^ 63) (inter : quorum_intersection ({} : R)) :
    Elected (messages k s) (members Q k) (messages k s) w ↔
      ∃ v : V, Chosen v ({} : R) s ∧ k.val (some v) = w := by
  have chosen (v : V) : Chosen v ({} : R) s ↔
      ∃ b : B, ∃ q : Q, ∀ a : A, a ∈ q →
        TSet.contains (.phase2b a b v : M) (s.msgs : L) = true := by
    cases s; rfl
  simp only [chosen]
  constructor
  · rintro ⟨x,hx,tag,yes,rfl⟩
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    cases m <;> simp [encode] at tag
    exact ⟨_,⟨_,(accepted_iff k s _ _ _ bound).mp yes⟩,rfl⟩
  · rintro ⟨v,⟨b,q,all⟩,rfl⟩
    obtain ⟨a,ha,_⟩ := inter q q
    have vote := (TSet.toList_contains_iff ..).mp (all a ha)
    exact ⟨_,List.mem_map.mpr ⟨_,vote,rfl⟩,rfl,
      (accepted_iff k s a b v bound).mpr ⟨q,all⟩,rfl⟩

theorem consistent_iff (k : Codec A V) (s : S) (zero : k.val none = 0)
    (bound : n + 2 ≤ 2 ^ 63) (inter : quorum_intersection ({} : R)) :
    scan (messages k s) (members Q k) (messages k s) 0 = true ↔ Consistency ({} : R) s := by
  have positive : ∀ x ∈ messages k s, x.tag = 4 → x.value ≠ 0 := by
    intro x h
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
    cases m <;> simp [encode]
    have hz : k.val none = 0#64 := zero
    rw [← hz,k.val_eq]
    simp
  have consistency : Consistency ({} : R) s ↔
      ∀ a b : V, Chosen a ({} : R) s ∧ Chosen b ({} : R) s → a = b := by
    cases s; rfl
  rw [scan_iff _ _ _ _ positive,consistency]
  simp only [Known,elected_iff k s _ bound inter,ne_eq,not_true_eq_false,false_and,or_false]
  constructor
  · intro h a b ab
    have eq := h _ _ ⟨a,ab.1,rfl⟩ ⟨b,ab.2,rfl⟩
    exact Option.some.inj ((k.val_eq _ _).mp eq)
  · rintro h _ _ ⟨a,ca,rfl⟩ ⟨b,cb,rfl⟩
    rw [h a b ⟨ca,cb⟩]

end PaxosNative
