module

public import VoteModel
public import Replicate
public import NetworkModel

/-! Exact effects of AppendEntries, including the original out-of-bounds
assertion and the empty/nonempty slice at next index zero. -/

@[expose] public section

namespace RaftReplicate
open Veil Raft RaftTimeout GenericLace.Native RaftVote

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev logAt (s : Snapshot n) (i : Server n) : List logEntry := FinmapLike.get s.log i
abbrev next (s : Snapshot n) (i j : Server n) : Nat := FinmapLike.get s.nextIndex (i,j)
abbrev committed (s : Snapshot n) (i : Server n) : Nat := FinmapLike.get s.commitIndex i

def message (s : Snapshot n) (i j : Server n) (t prev commit : Nat) : Packet n :=
  let xs := logAt s i
  { mtype := .AppendEntriesRequest, mterm := t, msource := i, mdest := j
    mlog := xs, mprevLogIndex := prev
    mprevLogTerm := if prev > 0 then (xs[prev-1]?.map (·.term)).getD 0 else 0
    mentries := (xs.drop prev).take 1, mcommitIndex := commit }

def request (s : Snapshot n) (i j : Server n) : Packet n :=
  message s i j (term s i) (next s i j - 1) (min (committed s i) (min (logAt s i).length (next s i j)))

def error (th : Config n) (s : Snapshot n) : Outcomes n :=
  [([], DivM.res (.error 4, bagState th s s.messages))]

def run (th : Config n) (s : Snapshot n) (i j : Server n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.AppendEntries.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs i j th s

private theorem slice (xs : List logEntry) (k : Nat) :
    (xs.drop (k-1)).take (min xs.length k + 1 - k) = (xs.drop (k-1)).take 1 := by
  by_cases h : k ≤ xs.length
  · rw [Nat.min_eq_right h, Nat.add_sub_cancel_left]
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp

theorem extracted_eq (th : Config n) (s : Snapshot n) (i j : Server n) :
    run th s i j =
      if i ≠ j ∧ role s i = .Leader then
        if next s i j - 1 ≤ (logAt s i).length then bagSuccess th s (sendMap s (request s i j))
        else error th s
      else [] := by
  by_cases hdiff : i ≠ j
  case neg =>
    simp only [hdiff, false_and, ite_false]
    conv => lhs; whnf
    erw [ite_eq_right hdiff]
    rfl
  simp only [ne_eq, hdiff, not_false_eq_true, true_and]
  conv => lhs; whnf
  erw [ite_eq_left hdiff]
  conv => lhs; whnf
  by_cases leader : role s i = .Leader
  case neg =>
    rw [ite_eq_right leader]
    erw [ite_eq_right leader]
    rfl
  rw [ite_eq_left leader]
  erw [ite_eq_left leader]
  conv => lhs; whnf
  unfold VeilExecM.assertSubtype
  by_cases fit : next s i j - 1 ≤ (logAt s i).length
  case neg =>
    rw [ite_eq_right fit]
    erw [dite_eq_right fit]
    rfl
  rw [ite_eq_left fit]
  erw [dite_eq_left fit]
  have prev :
      (if h : next s i j - 1 > 0 then
        (logAt s i)[next s i j - 1 - 1].term else 0) =
      (if next s i j - 1 > 0 then
        ((logAt s i)[next s i j - 1 - 1]?.map (·.term)).getD 0 else 0) := by
    split <;> rename_i h
    · simp [List.getElem?_eq_getElem (by omega : next s i j - 1 - 1 < (logAt s i).length)]
    · simp
  conv => rhs; dsimp only [request, message]
  conv => rhs; rw [← prev, ← slice]
  rfl

def encodeKey (m : Packet n) : Key :=
  ⟨.ofNat 64 m.mdest.val, .ofNat 64 m.msource.val, .ofNat 64 m.mterm,
    .ofNat 64 m.mprevLogIndex, .ofNat 64 m.mcommitIndex⟩

def reconstruct (s : Snapshot n) (k : Key) : Option (Packet n) :=
  if a : k.source.toNat < n then
    if b : k.dest.toNat < n then
      some (message s ⟨k.source.toNat,a⟩ ⟨k.dest.toNat,b⟩ k.term.toNat k.index.toNat k.last.toNat)
    else none
  else none

def dictionary (s : Snapshot n) := dictionaryFor s encodeKey (reconstruct s)

def header (s : Snapshot n) (i : Server n) (spare : W) : Key :=
  ⟨spare, .ofNat 64 i.val, .ofNat 64 (term s i), .ofNat 64 (logAt s i).length,
    .ofNat 64 (committed s i)⟩

structure Fits (s : Snapshot n) (i j : Server n) : Prop where
  ids : n < 2 ^ 64
  entries : (logAt s i).length < 2 ^ 63
  commit : committed s i < 2 ^ 63
  cursor : next s i j < 2 ^ 63
  table : (dictionary s).length < 2 ^ 64

theorem roundtrip (th : Config n) (s : Snapshot n) (i j : Server n)
    (bounds : inBounds th s) (fits : Fits s i j) :
    reconstruct s (encodeKey (request s i j)) = some (request s i j) := by
  have ht : term s i < 2 ^ 64 := by have := (bound_iff th s).mp bounds i; omega
  have h₁ := fits.cursor
  have h₂ := fits.commit
  have h₃ : next s i j - 1 < 2 ^ 64 := by omega
  have h₄ : min (committed s i) (min (logAt s i).length (next s i j)) < 2 ^ 64 := by omega
  simp [request, encodeKey, reconstruct, message, Nat.mod_eq_of_lt h₃, Nat.mod_eq_of_lt h₄,
    Nat.mod_eq_of_lt (Nat.lt_trans i.isLt fits.ids), Nat.mod_eq_of_lt (Nat.lt_trans j.isLt fits.ids),
    Nat.mod_eq_of_lt ht]

theorem pred_eq (k : Nat) (fit : k < 2 ^ 63) :
    prev (.ofNat 64 k) = .ofNat 64 (k-1) := by
  cases k with
  | zero => rfl
  | succ k =>
    have nz := RaftPackets.notZero k (by omega)
    simp only [prev, nz, ite_false, Nat.add_sub_cancel, RaftPackets.pred]

theorem clip_eq (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    clip (.ofNat 64 a) (.ofNat 64 b) = .ofNat 64 (min a b) := by
  unfold clip
  simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

omit [NeZero n] in
theorem packet_eq (s : Snapshot n) (i j : Server n) (spare : W) (fits : Fits s i j) :
    packet (header s i spare) (.ofNat 64 j.val) (.ofNat 64 (next s i j)) =
      encodeKey (request s i j) := by
  unfold packet header
  simp only [pred_eq _ fits.cursor, clip_eq _ _ fits.entries fits.cursor,
    clip_eq _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) fits.entries) fits.commit]
  rw [Nat.min_comm _ (committed s i)]
  rfl

def outcomes (th : Config n) (s : Snapshot n) (out : W × Key) : Outcomes n :=
  if out.1 = 0 then []
  else if out.1 = 3 then error th s
  else match reconstruct s out.2 with
    | none => []
    | some m => bagSuccess th s (TMap.insert m out.1.toNat (s.messages : Messages n))

def result (s : Snapshot n) (i j : Server n) (spare : W) : W × Key :=
  replicate (encode (role s i)) (header s i spare) (.ofNat 64 j.val)
    (.ofNat 64 (next s i j)) (dictionary s)

theorem successors (th : Config n) (s : Snapshot n) (i j : Server n) (spare : W)
    (bounds : inBounds th s) (fits : Fits s i j) :
    letI : LogSwitch := ⟨false⟩
    outcomes th s (result s i j spare) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (.AppendEntries i j) th s := by
  change _ = run th s i j
  rw [extracted_eq]
  have ok := roundtrip th s i j bounds fits
  have mem : encodeKey (request s i j) ∈ dictionary s ↔ (lookup s (request s i j)).getD 0 > 0 :=
    active s encodeKey (reconstruct s) _ ok
  have hd : (header s i spare).source ≠ BitVec.ofNat 64 j.val ↔ i ≠ j := by
    simp [header, Fin.val_inj, ← BitVec.toNat_inj, Nat.mod_eq_of_lt (Nat.lt_trans i.isLt fits.ids),
      Nat.mod_eq_of_lt (Nat.lt_trans j.isLt fits.ids)]
  have leader : encode (role s i) = 2 ↔ role s i = .Leader := by
    cases role s i <;> decide
  have previous : (header s i spare).index < prev (.ofNat 64 (next s i j)) ↔
      (logAt s i).length < next s i j - 1 := by
    have := fits.entries
    have := fits.cursor
    simp only [header, pred_eq _ fits.cursor, BitVec.lt_def, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [result, replicate, leader, hd, and_comm, previous,
    packet_eq _ _ _ _ fits, mem]
  split
  · by_cases valid : next s i j - 1 ≤ (logAt s i).length
    case neg =>
      simp only [Nat.lt_of_not_ge valid, valid, ite_false, ite_true]
      rfl
    simp only [Nat.not_lt.mpr valid, valid, ite_false, ite_true, sendMap]
    cases lookup s (request s i j) with
    | none => simp [outcomes, ok]
    | some k =>
      cases k with
      | zero => simp [outcomes, ok]
      | succ k =>
        have raised : (if k + 1 < 2 then k + 1 + 1 else 2) = 2 := by split <;> omega
        simp [outcomes, ok, raised]
  · rfl

end RaftReplicate
