module

public import Responses
public import PaxosPrepareSpec
public import PaxosResponderSpec
public import PaxosScan

@[expose] public section

namespace PaxosNative
open Veil Paxos PaxosResponder
open GenericLace.Native (W)

structure Codec (A V : Type) where
  acc : A → W
  val : Option V → W
  unpackAcc : W → A
  unpackVal : W → Option V
  acc_inv : ∀ a, unpackAcc (acc a) = a
  val_inv : ∀ v, unpackVal (val v) = v

variable {A V Q : Type} {n : Nat} {L C : Type}
local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "S" => Paxos.State (FieldConcreteType A V Q n L C)

def encode (k : Codec A V) : M → Row
  | .phase1a b => ⟨1, ballot b, 0, 0, 0⟩
  | .phase2a b v => ⟨2, ballot b, 0, 0, k.val (some v)⟩
  | .phase1b a b p v => ⟨3, ballot b, k.acc a, ballot p, k.val v⟩
  | .phase2b a b v => ⟨4, ballot b, k.acc a, 0, k.val (some v)⟩

def unpack (n : Nat) (w : W) : BallotTy n :=
  ⟨w.toNat % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem ballot_fits (bound : n + 2 ≤ 2^63) (b : B) : (ballot b).toNat < 2 ^ 63 := by
  rw [ballot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem unpack_ballot (bound : n + 2 ≤ 2^63) (b : B) : unpack n (ballot b) = b := by
  apply Fin.ext
  simp [unpack, ballot, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt (show b.val < 2^64 by omega)]

variable [Ord A] [TSet (PaxosMsg A V n) L]

def messages (k : Codec A V) (s : S) : List Row :=
  (TSet.toList (s.msgs : L)).map (encode k)

theorem messages_fit (k : Codec A V) (s : S) (bound : n + 2 ≤ 2^63) :
    ∀ x ∈ messages k s, x.bal.toNat < 2^63 := by
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  cases m <;> apply ballot_fits bound

theorem ballot_eq (bound : n + 2 ≤ 2^63) (a b : B) :
    ballot a = ballot b ↔ a = b := by
  constructor
  · intro e
    simpa only [unpack_ballot bound] using congrArg (unpack n) e
  · exact congrArg ballot

theorem ballot_zero (bound : n + 2 ≤ 2^63) (b : B) : ballot b = 0 ↔ b = 0 :=
  ballot_eq bound b 0

theorem has_prepare (k : Codec A V) (s : S) (b : B) (bound : n + 2 ≤ 2^63) :
    existsRequest 1 (ballot b) (messages k s) = true ↔
      TSet.contains (Msg.phase1a b : M) (s.msgs : L) = true := by
  rw [TSet.toList_contains_iff]
  simp only [existsRequest, messages, List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, ht, hb⟩
    cases m <;> simp [encode, ballot_eq bound] at ht hb
    exact hb ▸ hm
  · intro h
    exact ⟨_, ⟨_, h, rfl⟩, rfl, rfl⟩

theorem has_proposal (k : Codec A V) (s : S) (b : B) (bound : n + 2 ≤ 2^63) :
    existsRequest 2 (ballot b) (messages k s) = true ↔
      ∃ v, TSet.contains (Msg.phase2a b v : M) (s.msgs : L) = true := by
  simp only [TSet.toList_contains_iff, existsRequest, messages,
    List.any_eq_true, List.mem_map, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, ht, hb⟩
    cases m <;> simp [encode, ballot_eq bound] at ht hb
    exact ⟨_, hb ▸ hm⟩
  · rintro ⟨v,h⟩
    exact ⟨_, ⟨_, h, rfl⟩, rfl, rfl⟩

variable [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

def acceptor (k : Codec A V) (s : S) (a : A) : Slot :=
  ⟨k.acc a, ballot (FinmapLike.get s.maxBal a), ballot (FinmapLike.get s.maxVBal a),
    k.val (FinmapLike.get s.maxVal a)⟩

/-- Decode one persistent-state delta over its unchanged parent. All information
written to the successor is read directly from the five-word result row. -/
def successor (k : Codec A V) (s : S) (x : Row) : S :=
  let b := unpack n x.bal
  let a := k.unpackAcc x.acc
  let v := k.unpackVal x.value
  if x.tag = 1 then PaxosPrepare.send b s
  else if x.tag = 2 then PaxosPropose.send b (v.getD default) s
  else if x.tag = 3 then
    { s with msgs := TSet.insert (Msg.phase1b a b (unpack n x.prior) v : M) (s.msgs : L)
             maxBal := FinmapLike.insert a b s.maxBal }
  else vote a b (v.getD default) s

def decode (k : Codec A V) (s : S) (xs : List Row) :
    TsilT (PeDivM (List Choice)) (Except Int PUnit × S) :=
  xs.map fun x => ([], DivM.res (.ok PUnit.unit, successor k s x))

variable [Repr A] [Repr V]

private theorem flatMap_one {α β : Type} (f : α → β) (xs : List α) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

theorem promises (k : Codec A V) (s : S) (a : A) (bound : n + 2 ≤ 2^63) :
    run1b a s = decode k s (responses 1 (acceptor k s a) (messages k s)) := by
  rw [promise_correct a s (by omega), decode, responses, messages]
  rw [List.filter_map, List.map_map, List.map_map]
  have test (m : M) :
      decide (enabled 1 (tag m) (ballot m.ballot) (ballot (FinmapLike.get s.maxBal a)) = 1) =
        (triggered 1 (acceptor k s a) ∘ encode k) m := by
    rw [Bool.eq_iff_iff]
    cases m <;> simp [triggered, enabled, tag, encode, acceptor, Msg.ballot]
    exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
  simp only [test, flatMap_one]
  apply List.map_congr_left
  intro m hm
  have yes := (List.mem_filter.mp hm).2
  cases m <;> simp [triggered, encode, acceptor] at yes
  simp [encode, acceptor, reply, successor, Msg.ballot, unpack_ballot bound, k.acc_inv, k.val_inv, promise]

theorem votes (k : Codec A V) (s : S) (a : A) (bound : n + 2 ≤ 2^63) :
    run2b a s = decode k s (responses 2 (acceptor k s a) (messages k s)) := by
  rw [vote_correct a s (by omega), decode, responses, messages]
  rw [List.filter_map, List.map_map, List.map_map]
  have test (m : M) :
      decide (enabled 2 (tag m) (ballot m.ballot) (ballot (FinmapLike.get s.maxBal a)) = 1) =
        (triggered 2 (acceptor k s a) ∘ encode k) m := by
    rw [Bool.eq_iff_iff]
    cases m <;> simp [triggered, enabled, tag, encode, acceptor, Msg.ballot, BitVec.le_def, BitVec.lt_def]
  simp only [test, flatMap_one]
  apply List.map_congr_left
  intro m hm
  have yes := (List.mem_filter.mp hm).2
  cases m <;> simp [triggered, encode, acceptor] at yes
  simp [encode, acceptor, reply, successor, Msg.ballot, unpack_ballot bound, k.acc_inv, k.val_inv]

omit [Repr A] [Repr V] in
theorem prepares (k : Codec A V) (s : S) (b : B) (bound : n + 2 ≤ 2^63) :
    PaxosPrepare.run b s = decode k s (request 1 (ballot b) 0 (messages k s)) := by
  rw [PaxosPrepare.run_spec, request]
  simp only [ballot_zero bound, has_prepare k s b bound]
  split
  · rename_i h
    rw [ite_eq_right (not_or.mpr h)]
    simp [decode, successor, unpack_ballot bound]
  · rename_i h
    rw [ite_eq_left (by grind)]
    rfl

end PaxosNative
