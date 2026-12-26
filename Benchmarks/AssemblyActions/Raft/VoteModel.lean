module

public import Vote
public import RaftElectionModel

@[expose] public section

namespace RaftVote
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def encodeKey (m : Message (Server n)) : Key :=
  ⟨.ofNat 64 m.mdest.val, .ofNat 64 m.msource.val, .ofNat 64 m.mterm,
    .ofNat 64 m.mlastLogIndex, .ofNat 64 m.mlastLogTerm⟩

def message (n : Nat) (k : Key) : Option (Message (Server n)) :=
  if a : k.source.toNat < n then
    if b : k.dest.toNat < n then
      some { mtype := .RequestVoteRequest, mterm := k.term.toNat
             msource := ⟨k.source.toNat,a⟩, mdest := ⟨k.dest.toNat,b⟩
             mlastLogTerm := k.last.toNat, mlastLogIndex := k.index.toNat }
    else none
  else none

/-- The active dictionary depends only on the current bag. The round-trip
test excludes non-vote messages and malformed records whose extra fields
differ from the model's defaults. -/
def dictionaryFor (s : Snapshot n) (project : Message (Server n) → Key)
    (reconstruct : Key → Option (Message (Server n))) : List Key :=
  (s.messages : Messages n).toList.filterMap fun (m, count) =>
    if count > 0 ∧ reconstruct (project m) = some m then some (project m) else none

def dictionary (s : Snapshot n) := dictionaryFor s encodeKey (message n)

def header (s : Snapshot n) (i : Server n) (spare : W) : Key :=
  let xs : List logEntry := FinmapLike.get s.log i
  ⟨spare, .ofNat 64 i.val, .ofNat 64 (term s i), .ofNat 64 xs.length, .ofNat 64 (LastTerm xs)⟩

structure Fits (s : Snapshot n) (i : Server n) : Prop where
  ids : n < 2 ^ 64
  entries : (FinmapLike.get s.log i : List logEntry).length < 2 ^ 64
  last : LastTerm (FinmapLike.get s.log i) < 2 ^ 64
  table : (dictionary s).length < 2 ^ 64

theorem roundtrip (th : Config n) (s : Snapshot n) (i j : Server n)
    (bounds : inBounds th s) (fits : Fits s i) :
    message n (encodeKey (request s i j)) = some (request s i j) := by
  have ht : term s i < 2 ^ 64 := by have := (bound_iff th s).mp bounds i; omega
  simp [request, encodeKey, message, Nat.mod_eq_of_lt fits.entries, Nat.mod_eq_of_lt fits.last,
    Nat.mod_eq_of_lt (Nat.lt_trans i.isLt fits.ids), Nat.mod_eq_of_lt (Nat.lt_trans j.isLt fits.ids),
    Nat.mod_eq_of_lt ht]

omit [NeZero n] in
theorem active (s : Snapshot n) (project : Message (Server n) → Key)
    (reconstruct : Key → Option (Message (Server n))) (m : Message (Server n))
    (ok : reconstruct (project m) = some m) :
    project m ∈ dictionaryFor s project reconstruct ↔ (TMap.lookup m (s.messages : Messages n) : Option Nat).getD 0 > 0 := by
  have same : (s.messages : Messages n)[m]? = (TMap.lookup m s.messages : Option Nat) :=
    Std.ExtDTreeMap.Const.get?_eq_get?
  rw [← same]
  rw [dictionaryFor, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,k⟩, mem, h⟩
    simp only at h
    split at h
    · rename_i pos
      have eq := Option.some.inj h
      have same := pos.2
      rw [eq, ok] at same
      have := Option.some.inj same
      subst a
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp mem]
      exact pos.1
    contradiction
  · intro pos
    cases h : (s.messages : Messages n)[m]? with
    | none => rw [h] at pos; exact False.elim (Nat.lt_irrefl _ pos)
    | some k =>
      rw [h] at pos
      exact ⟨(m,k), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h,
        ite_eq_left ⟨pos, ok⟩⟩

def outcomes (th : Config n) (s : Snapshot n) (out : W × Key) : Outcomes n :=
  if out.1 = 0 then []
  else match message n out.2 with
    | none => []
    | some m => [([], DivM.res (.ok (), { s with
        allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
        messages := TMap.insert m out.1.toNat (s.messages : Messages n) }))]

theorem successors (th : Config n) (s : Snapshot n) (i j : Server n) (spare : W)
    (bounds : inBounds th s) (fits : Fits s i) :
    letI : LogSwitch := ⟨false⟩
    outcomes th s (send (encode (role s i)) (header s i spare) (.ofNat 64 j.val) (dictionary s)) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (.RequestVote i j) th s := by
  change _ = runRequestVote th s i j
  rw [runRequestVote_eq]
  have ok := roundtrip th s i j bounds fits
  have mem : encodeKey (request s i j) ∈ dictionary s ↔ (prior s i j).getD 0 > 0 :=
    active s encodeKey (message n) _ ok
  have candidate : encode (role s i) = 1 ↔ role s i = .Candidate := by
    cases role s i <;> decide
  simp only [send, candidate]
  split
  · change outcomes th s
      (if encodeKey (request s i j) ∈ dictionary s then 2 else 1, encodeKey (request s i j)) = _
    simp only [mem]
    cases prior s i j with
    | none => simp only [outcomes, Option.getD_none, Nat.lt_irrefl, ite_false, ok]; rfl
    | some k =>
      cases k with
      | zero => simp only [outcomes, Option.getD_some, Nat.lt_irrefl, ite_false, ok]; rfl
      | succ k =>
        have raisedTwo : raised (some (k+1)) = 2 := by
          simp only [raised]
          split <;> omega
        simp only [raisedTwo, Option.getD_some, Nat.succ_pos, ite_true, outcomes, ok]
        rfl
  · rfl

end RaftVote
