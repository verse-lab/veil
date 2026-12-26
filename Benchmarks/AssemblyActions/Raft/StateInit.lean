module

public import StateModel

@[expose] public section

namespace RaftWords
open Veil Raft RaftTimeout RaftInitialize
open GenericLace.Native (W)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def block (r : RaftRows.Row) : List W :=
  [r.role, r.term, r.vote, r.sent, r.grants, r.voterLog, r.commit, r.replication]

@[simp] private theorem digit0 : Codec.digits 0 = [0] := by
  rw [Codec.digits, ite_eq_left (by decide)]; rfl

@[simp] private theorem digit1 : Codec.digits 1 = [1] := by
  rw [Codec.digits, ite_eq_left (by decide)]; rfl

theorem blankHeader (n : Nat) [NeZero n] :
    (headerCode n).put (header (initial n)) = ⟨block blank, []⟩ := by
  simp only [header, initial, getFill]
  simp only [headerCode, Codec.pair, Codec.optional, ↓reduceIte]
  have msg : (TMap.empty (Message (Server n)) Nat : Messages n) = ∅ := rfl
  have elections : (TSet.empty : Elections n).val = [] := rfl
  have logs : (TSet.empty : Logs).val = [] := rfl
  simp [Codec.nat, Codec.via, Codec.list, bool, ordered, tree, Tape.join, block, blank,
    msg, elections, logs]

theorem blankServer (i : Server n) :
    (serverCode n).put (server (initial n) i) = ⟨block blank, []⟩ := by
  simp only [server, role, term, initial, getFill, getBoth]
  simp only [serverCode, Codec.pair, Codec.optional, ↓reduceIte]
  have grants : (TSet.empty : Members n).val = [] := rfl
  have votes : (TMap.empty (Server n) (List logEntry) : Voters n) = ∅ := rfl
  simp [Codec.nat, Codec.via, Codec.list, bool, ordered, tree, voters, roleCode, voteCode,
    Tape.join, block, blank, RaftReceive.asNat, RaftReceive.idOf, grants, votes]

private theorem blanks (xs : List Tape) :
    (xs.foldr Tape.join ⟨[], []⟩).fields = xs.flatMap Tape.fields ∧
    (xs.foldr Tape.join ⟨[], []⟩).payload = xs.flatMap Tape.payload := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => simp [Tape.join, ih]

theorem serialized_initial (n : Nat) [NeZero n] :
    key (initial n) = (List.replicate (n+1) blank).flatMap block := by
  change ((headerCode n).put (header (initial n)) |>.join
    ((Codec.vector n (serverCode n)).put (server (initial n)))).flat = _
  rw [blankHeader]
  simp only [Codec.vector, blankServer, Tape.flat, Tape.join, (blanks _).1, (blanks _).2]
  rw [List.replicate_succ, List.flatMap_cons]
  have const (x : Tape) (k : Nat) : (List.ofFn fun (_ : Fin k) => x) = List.replicate k x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.ofFn_succ, ih, List.replicate_succ]
  simp [const, List.flatMap_replicate]

end RaftWords
