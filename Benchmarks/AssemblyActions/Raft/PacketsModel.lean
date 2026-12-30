module

public import Packets
public import NetworkModel

/-! The immutable key vector uses exactly the order chosen by Veil. Each
output entry replaces one multiplicity and includes the pre-state logs. -/

@[expose] public section

namespace RaftPackets
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def encodeFrom (s : Snapshot n) (i : Nat) : List (Packet n) → List Entry
  | [] => []
  | m::ms => (.ofNat 64 i, .ofNat 64 ((lookup s m).getD 0)) :: encodeFrom s (i+1) ms

def entries (s : Snapshot n) : List Entry := encodeFrom s 0 (packets s)

omit [NeZero n] in
theorem entries_length (s : Snapshot n) : (entries s).length = (packets s).length := by
  suffices ∀ xs : List (Packet n), ∀ i, (encodeFrom s i xs).length = xs.length from this _ _
  intro xs
  induction xs with
  | nil => intro i; rfl
  | cons m ms ih => simp [encodeFrom, ih]

def decodeEntry (th : Config n) (s : Snapshot n) (y : Entry) :=
  match (packets s)[y.1.toNat]? with
  | none => []
  | some m => bagSuccess th s (TMap.insert m y.2.toNat (s.messages : Messages n))

def outputs (th : Config n) (s : Snapshot n) (ys : List Entry) :=
  ys.flatMap (decodeEntry th s)


def label (duplicate : Bool) : Raft.Label (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs :=
  if duplicate then .DuplicateMessage else .DropMessage

omit [NeZero n] in
private theorem decode_candidate (th : Config n) (s : Snapshot n) (m : Packet n)
    (i : Nat) (small : i < 2 ^ 64) (key : (packets s)[i]? = some m)
    (duplicate : Bool) (k : W) :
    outputs th s (candidate duplicate (.ofNat 64 i, k)).toList =
      netDecode th s m (RaftTimeout.network (tag duplicate) k) := by
  have dec (v : W) :
      outputs th s [(.ofNat 64 i, v)] =
        bagSuccess th s (TMap.insert m v.toNat (s.messages : Messages n)) := by
    simp [outputs, decodeEntry, Nat.mod_eq_of_lt small, key]
  cases duplicate with
  | false =>
    by_cases zero : k = 0
    · subst k; rfl
    simp only [candidate, Bool.false_eq_true, ite_false, zero, Option.toList_some, dec,
      tag, RaftTimeout.network, show ¬ (0 : W) = 1 by decide, netDecode]
    have nz : 0 < k.toNat := by apply Nat.pos_of_ne_zero; simpa [← BitVec.toNat_inj] using zero
    rw [BitVec.toNat_sub_of_le (by exact nz)]
    rfl
  | true =>
    by_cases one : k = 1
    · subst k; rw [show (candidate true (.ofNat 64 i, 1)).toList = [(.ofNat 64 i, 2)] by rfl, dec]
      rfl
    simp only [candidate, ite_true, one, ite_false, tag, RaftTimeout.network, netDecode]
    rfl

omit [NeZero n] in
private theorem outputs_eq (th : Config n) (s : Snapshot n) (duplicate : Bool)
    (size : (packets s).length < 2 ^ 64) :
    outputs th s (enumerate duplicate (entries s)) = netRows th s (tag duplicate) := by
  suffices ∀ xs : List (Packet n), ∀ i, (packets s).drop i = xs →
      outputs th s (enumerate duplicate (encodeFrom s i xs)) =
        xs.flatMap (fun m => netDecode th s m
          (RaftTimeout.network (tag duplicate) (.ofNat 64 ((lookup s m).getD 0)))) from
    this _ 0 rfl
  intro xs
  induction xs with
  | nil => intro i _; rfl
  | cons m ms ih =>
    intro i h
    have key : (packets s)[i]? = some m := by
      simpa [List.head?_drop] using congrArg List.head? h
    have small : i < 2 ^ 64 := Nat.lt_trans (List.getElem?_eq_some_iff.mp key).choose size
    have tail : (packets s).drop (i+1) = ms := by
      simpa [List.drop_drop] using congrArg (List.drop 1) h
    rw [encodeFrom, List.flatMap_cons, ← ih _ tail, ← decode_candidate th s m i small key]
    simp only [outputs, enumerate, List.filterMap_cons]
    split <;> rename_i eq <;> simp [eq]

theorem successors (th : Config n) (s : Snapshot n) (duplicate : Bool)
    (size : (packets s).length < 2 ^ 64) (fits : fitsCounts s) :
    letI : LogSwitch := ⟨false⟩
    outputs th s (enumerate duplicate (entries s)) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (label duplicate) th s := by
  rw [outputs_eq th s duplicate size]
  cases duplicate
  · exact drop_correct th s fits
  · exact duplicate_correct th s fits

end RaftPackets
