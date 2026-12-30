module

public import Examples.TLA.Paxos
public import PaxosResponder

@[expose] public section

namespace PaxosResponder
open Veil Paxos

private theorem select {α : Type} [Enumeration α] (p : α → Bool) :
    (Enumeration.allValues : List {x : α // p x = true}).unattach =
    (Enumeration.allValues : List α).filter p := by
  change (List.filterMap (fun x => if h : p x = true then some (⟨x,h⟩ : {x // p x = true}) else none)
    (Enumeration.allValues : List α)).unattach = _
  induction (Enumeration.allValues : List α) with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

private theorem messages {α L : Type} [TSet α L] (msgs : L) :
    TSet.toList msgs = (Enumeration.allValues : List {m : α // m ∈ msgs}).map Subtype.val :=
  (List.attachWith_map_subtype_val _).symm

def tag {A V : Type} {n : Nat} : PaxosMsg A V n → BitVec 64
  | .phase1a _ => 1
  | .phase2a _ _ => 2
  | _ => 0

def ballot {n : Nat} (b : BallotTy n) := BitVec.ofNat 64 b.val

private theorem toNat_ballot {n : Nat} (bound : n + 2 ≤ 2^64) (b : BallotTy n) :
    (ballot b).toNat = b.val := by
  rw [ballot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt bound)]

private theorem first {A V : Type} {n : Nat} (bound : n + 2 ≤ 2^64)
    (m : PaxosMsg A V n) (prior : BallotTy n) :
    decide (enabled 1 (tag m) (ballot m.ballot) (ballot prior) = 1) =
    (match m with | .phase1a b => decide (b > prior) | _ => false) := by
  cases m <;> simp [enabled, tag, Msg.ballot, BitVec.lt_def, BitVec.le_def, toNat_ballot bound, Fin.lt_def]

private theorem second {A V : Type} {n : Nat} (bound : n + 2 ≤ 2^64)
    (m : PaxosMsg A V n) (prior : BallotTy n) :
    decide (enabled 2 (tag m) (ballot m.ballot) (ballot prior) = 1) =
    (match m with | .phase2a b _ => decide (b ≥ prior) | _ => false) := by
  cases m <;> simp [enabled, tag, Msg.ballot, BitVec.lt_def, BitVec.le_def, toNat_ballot bound, Fin.le_def]

variable {A V Q : Type} {n : Nat} {L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]

local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "R" => Theory A V Q n L C
local notation "S" => State (FieldConcreteType A V Q n L C)
variable [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

variable [Repr A] [Repr V]

def run1b (a : A) (s : S) :=
  letI : LogSwitch := ⟨false⟩
  Phase1b.ext.extracted R S A V Q n L C a {} s

def run2b (a : A) (s : S) :=
  letI : LogSwitch := ⟨false⟩
  Phase2b.ext.extracted R S A V Q n L C a {} s

def promise (a : A) (b : B) (s : S) : S :=
  { s with msgs := TSet.insert (Msg.phase1b a b (FinmapLike.get s.maxVBal a) (FinmapLike.get s.maxVal a) : M) (s.msgs : L)
           maxBal := FinmapLike.insert a b s.maxBal }

def vote (a : A) (b : B) (v : V) (s : S) : S :=
  { s with msgs := TSet.insert (Msg.phase2b a b v : M) (s.msgs : L)
           maxBal := FinmapLike.insert a b s.maxBal
           maxVBal := FinmapLike.insert a b s.maxVBal
           maxVal := FinmapLike.insert a (some v) s.maxVal }

theorem response1b (a : A) (s : S) :
    run1b a s = ((Enumeration.allValues : List { m : M // m ∈ (s.msgs : L) }).filter fun m =>
      match m.val with
      | .phase1a b => decide (b > FinmapLike.get s.maxBal a)
      | _ => false).flatMap (fun x =>
          [([], DivM.res (.ok PUnit.unit,promise a x.val.ballot s))]) := by
  change List.flatMap _ _ = _
  congr 1
  apply select

theorem response2b (a : A) (s : S) :
    run2b a s = ((Enumeration.allValues : List { m : M // m ∈ (s.msgs : L) }).filter fun m =>
      match m.val with
      | .phase2a b _ => decide (b ≥ FinmapLike.get s.maxBal a)
      | _ => false).flatMap (fun x =>
          [([], DivM.res (.ok PUnit.unit,vote a x.val.ballot (match x.val with | .phase2a _ v => v | _ => default) s))]) := by
  change List.flatMap _ _ = _
  congr 1
  apply select

theorem promise_correct (a : A) (s : S) (bound : n + 2 ≤ 2^64) :
    run1b a s =
      ((TSet.toList (s.msgs : L)).filter fun m =>
        decide (enabled 1 (tag m) (ballot m.ballot) (ballot (FinmapLike.get s.maxBal a)) = 1)
      ).flatMap fun m => [([], DivM.res (.ok PUnit.unit,promise a m.ballot s))] := by
  rw [response1b, messages, List.filter_map, List.flatMap_map]
  simp only [Function.comp_def, first bound]
  rfl

theorem vote_correct (a : A) (s : S) (bound : n + 2 ≤ 2^64) :
    run2b a s =
      ((TSet.toList (s.msgs : L)).filter fun m =>
        decide (enabled 2 (tag m) (ballot m.ballot) (ballot (FinmapLike.get s.maxBal a)) = 1)
      ).flatMap fun m => [([], DivM.res (.ok PUnit.unit,
         vote a m.ballot (match m with | .phase2a _ v => v | _ => default) s))] := by
  rw [response2b, messages, List.filter_map, List.flatMap_map]
  simp only [Function.comp_def, second bound]
  rfl

end PaxosResponder
