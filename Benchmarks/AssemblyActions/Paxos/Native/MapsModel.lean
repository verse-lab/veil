module

public import Maps
public import Expand

@[expose] public section

namespace PaxosNative
open Veil Paxos PaxosResponder GenericLace.Native Maps

private theorem filled_table {A B D : Type} [DecidableEq A] [FinmapLike A B D] [LawfulFinmapLike D]
    (keys : List A) (d : D) (value : B) (a : A)
    (h : a ∈ keys ∨ FinmapLike.get d a = value) :
    FinmapLike.get (keys.foldl (fun m k => FinmapLike.insert k value m) d) a = value := by
  induction keys generalizing d with
  | nil => simpa using h
  | cons k ks ih =>
    rw [List.foldl_cons]
    apply ih
    rw [LawfulFinmapLike.insert_get]
    simp only [List.mem_cons] at h
    split <;> grind

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]
  [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "S" => Paxos.State (FieldConcreteType A V Q n L C)
local notation "R" => Theory A V Q n L C
local notation "K" => Label A V Q n L C

def initial : S :=
  let keys := (Enumeration.allValues : List A)
  let s : S := default
  { msgs := TSet.empty (α := M)
    maxBal := keys.foldl (fun m a => FinmapLike.insert a (0 : B) m) s.maxBal
    maxVBal := keys.foldl (fun m a => FinmapLike.insert a (0 : B) m) s.maxVBal
    maxVal := keys.foldl (fun m a => FinmapLike.insert a (none : Option V) m) s.maxVal }

theorem initial_messages (k : Codec A V) :
    messages k (initial : S) = [] := by
  change List.map _ (TSet.toList (TSet.empty : L)) = []
  have empty : TSet.toList (TSet.empty : L) = ([] : List M) := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m
    rw [← TSet.toList_contains_iff, TSet.empty_contains]
    decide
  rw [empty]
  rfl

def slots (k : Codec A V) (s : S) := (Enumeration.allValues : List A).map (acceptor k s)

def reset (k : Codec A V) : Row := ⟨0,0,0,0,k.val none⟩

def keysOnly (k : Codec A V) :=
  (Enumeration.allValues : List A).map fun a => Slot.mk (k.acc a) 0 0 0

theorem initial_slots (k : Codec A V) :
    (keysOnly k).map (applyRow (reset k)) = slots k (initial : S) := by
  rw [keysOnly, slots, List.map_map]
  apply List.map_congr_left
  intro a ha
  have bal : FinmapLike.get (initial : S).maxBal a = (0 : B) :=
    filled_table _ (default : S).maxBal _ a (.inl ha)
  have prior : FinmapLike.get (initial : S).maxVBal a = (0 : B) :=
    filled_table _ (default : S).maxVBal _ a (.inl ha)
  have val : FinmapLike.get (initial : S).maxVal a = (none : Option V) :=
    filled_table _ (default : S).maxVal _ a (.inl ha)
  simp [acceptor, bal, prior, val, applyRow, reset]
  rfl

theorem slots_fit (k : Codec A V) (s : S) (bound : n + 2 ≤ 2 ^ 63) :
    ∀ x ∈ slots k s, fits x := by
  simp only [slots, List.forall_mem_map]
  intro a _
  exact ⟨ballot_fits bound _, ballot_fits bound _⟩

theorem verdict_typeOK (k : Codec A V) (s : S) (bound : n + 2 ≤ 2 ^ 63) :
    verdict (slots k s) 1 = 1 ↔ TypeOK ({} : R) s := by
  rw [verdict_one, and_iff_right rfl]
  simp only [slots, List.forall_mem_map, Enumeration.complete, forall_const, acceptor,
    BitVec.le_def, ballot_nat bound]
  cases s
  rfl

theorem step_slots (k : Codec A V) (s : S) (m : M) (bound : n + 2 ≤ 2 ^ 63) :
    (slots k s).map (applyRow (encode k m)) = slots k (successor k s (encode k m)) := by
  simp only [slots, List.map_map]
  apply List.map_congr_left
  intro a _
  cases m with
  | phase1a b | phase2a b v =>
    simp [applyRow, encode, successor, acceptor, PaxosPrepare.send, PaxosPropose.send]
  | phase1b i b p v | phase2b i b v =>
    by_cases h : a = i
    · subst a
      simp [applyRow, encode, successor, acceptor, vote, k.acc_inv, k.val_inv,
        unpack_ballot bound, LawfulFinmapLike.insert_get]
    · simp [applyRow, encode, successor, acceptor, vote, k.acc_eq, k.acc_inv, k.val_inv,
        unpack_ballot bound, LawfulFinmapLike.insert_get, h, Ne.symm h]

variable [Enumeration V] [Enumeration Q] [Enumeration C]
  [∀ (a : A) (q : Q), Decidable (a ∈ q)]

/-- Every change emitted by the complete expansion routine is a typed
message suitable for the map and sorted message insertion routines. -/
theorem typed (k : Codec A V) (s : S) (ls : List K) :
    ∀ x ∈ (parameters Q C k).expand (messages k s) (ls.map (encodeAction k s)),
      ∃ m : M, encode k m = x := by
  rw [Parameters.expand, List.flatMap_map]
  rw [List.forall_mem_flatMap]
  intro l _
  change ∀ x ∈ runLabel k s l, _
  cases l with
  | Phase1a b =>
    simp only [runLabel, encodeAction, Parameters.run, request]
    split
    · simp
    · rintro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨.phase1a b,rfl⟩
  | Phase2a b =>
    rw [run_propose]
    simp only [proposals, List.forall_mem_flatMap]
    intro v _ q _ c _
    split
    · rw [request]
      split
      · simp
      · rintro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨.phase2a b v,rfl⟩
    · simp
  | Phase1b a | Phase2b a =>
    simp only [runLabel, encodeAction, Parameters.run, responses, List.forall_mem_map, messages]
    intro x h
    obtain ⟨hx,trigger⟩ := List.mem_filter.mp h
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    cases m <;> simp [encode, triggered] at trigger
    first | exact ⟨.phase1b a _ _ _, rfl⟩ | exact ⟨.phase2b a _ _,rfl⟩

variable [Repr A] [Repr V] [Display V] [Display Q] [Display L] [Display C]

theorem initial_eq :
    letI : LogSwitch := ⟨false⟩
    (Paxos.enumerableTransitionSystem A V Q n L C {}).initStates = [initial] := by
  letI : LogSwitch := ⟨false⟩
  rfl

end PaxosNative
