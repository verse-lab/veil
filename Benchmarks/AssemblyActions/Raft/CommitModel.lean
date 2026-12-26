module

public import Commit
public import AppendModel
public import RaftElectionModel
public import NetworkModel

/-! Exact agreement with Raft's AdvanceCommitIndex. The input is the row
of match indices for all *other* servers. The leader counts exactly once.
No quorum, maximum or prefix comparison is computed by the caller. -/

@[expose] public section

namespace RaftCommit
open Veil Raft RaftTimeout GenericLace.Native RaftPackets
open RaftAppend (encodeEntry decodeEntry logAt encodedLog)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

abbrev old (s : Snapshot n) : List logEntry := s.committedLog
abbrev matchAt (s : Snapshot n) (i j : Server n) : Nat := FinmapLike.get s.matchIndex (i,j)
abbrev committed (s : Snapshot n) (i : Server n) : Nat := FinmapLike.get s.commitIndex i

def input (th : Config n) (s : Snapshot n) (i : Server n) : Data :=
  ⟨encode (role s i), word (term s i), committed s i, servers th,
   (th.Server.val.filter (fun j => decide (j ≠ i))).map (matchAt s i),
   encodedLog s i, (old s).map encodeEntry⟩

def agrees (th : Config n) (s : Snapshot n) (i : Server n) (k : Nat) : Nat :=
  TSet.count (TSet.insert i (TSet.filter th.Server fun j => decide (matchAt s i j ≥ k)) : Members n)

def indexes (th : Config n) (s : Snapshot n) (i : Server n) (m : Nat) :=
  (List.range' 1 m).filter fun k => decide (agrees th s i k * 2 > servers th)

def chosen (th : Config n) (s : Snapshot n) (i : Server n) (m : Nat) :=
  match (indexes th s i m).max? with
  | some k =>
    if (logAt s i)[k-1]?.map logEntry.term = some (term s i) then k else committed s i
  | none => committed s i

def commitLog (s : Snapshot n) (i : Server n) (k : Nat) : List logEntry :=
  if k > 1 then (logAt s i).take k else []

def error (th : Config n) (s : Snapshot n) : Outcomes n :=
  [([], DivM.res (.error 10, bagState th s s.messages))]

def good (th : Config n) (s : Snapshot n) (i : Server n) (k : Nat) (decrease : Bool) : Outcomes n :=
  [([], DivM.res (.ok (), { bagState th s s.messages with
    commitIndex := FinmapLike.insert i k s.commitIndex
    committedLogDecrease := decrease
    committedLog := commitLog s i k }))]

def altered (prior next : List logEntry) (k : Nat) :=
  decide (k < prior.length ∨ ∃ j, j < prior.length ∧ prior[j]? ≠ next[j]?)

def run (th : Config n) (s : Snapshot n) (i : Server n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.AdvanceCommitIndex.ext.extracted (Config n) (Snapshot n) (Server n) (Members n)
    serverStates_IndT (Messages n) (Voters n) (Elections n) Logs i th s

theorem extracted_eq (th : Config n) (s : Snapshot n) (i : Server n) :
    run th s i =
    if role s i = .Leader then
      let k := chosen th s i (logAt s i).length
      if k ≤ 1 ∨ k ≤ (logAt s i).length then
        good th s i k (altered (old s) (commitLog s i k) k)
      else error th s
    else [] := by
  conv => lhs; whnf
  by_cases leader : role s i = .Leader
  case neg =>
    erw [ite_eq_right leader, ite_eq_right leader]
    rfl
  erw [ite_eq_left leader, ite_eq_left leader]
  conv => lhs; whnf
  let k := chosen th s i (logAt s i).length
  by_cases valid : k ≤ 1 ∨ k ≤ (logAt s i).length
  · have eq : (@VeilExecM.assert .external (Config n) (Snapshot n) (k ≤ 1 ∨ k ≤ (logAt s i).length) _ 10) =
        pure () := by rw [VeilExecM.assert, ite_eq_left valid]
    erw [eq, ite_eq_left valid]
    rfl
  · have eq : (@VeilExecM.assert .external (Config n) (Snapshot n) (k ≤ 1 ∨ k ≤ (logAt s i).length) _ 10) =
        throw 10 := by rw [VeilExecM.assert, ite_eq_right valid]
    erw [eq, ite_eq_right valid]
    rfl

omit [NeZero n] in
theorem majority (th : Config n) (s : Snapshot n) (i : Server n) (k : Nat) :
    (input th s i).servers < 2 + 2 * votes (input th s i).peers k ↔
      agrees th s i k * 2 > servers th := by
  let p := fun j => decide (k ≤ matchAt s i j)
  let q := fun j => decide (j ≠ i)
  let peers := (th.Server.val.filter q).filter p
  let yes := OrdList.sortedInsertNoDup i (th.Server.val.filter p)
  have nd := OrdList.sorted_nodup th.Server.property
  have left : yes.Nodup := OrdList.sorted_nodup
    (OrdList.sortedInsertNoDup_sorted _ _ (OrdList.sorted_filter _ _ th.Server.property))
  have right : (i :: peers).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (nd.filter q).filter p⟩
    simp [peers, q]
  have perm : yes.Perm (i :: peers) := by
    rw [List.perm_ext_iff_of_nodup left right]
    intro j
    simp only [yes, peers, OrdList.sortedInsertNoDup_mem, List.mem_filter, List.mem_cons,
      q, decide_eq_true_eq]
    grind
  have exactCount : agrees th s i k = votes (input th s i).peers k + 1 := by
    change yes.length = (((th.Server.val.filter q).map (matchAt s i)).filter
      (fun x => decide (k ≤ x))).length + 1
    rw [List.filter_map, List.length_map]
    exact perm.length_eq
  rw [exactCount]
  change servers th < _ ↔ _
  omega

omit [NeZero n] in
theorem max_more (th : Config n) (s : Snapshot n) (i : Server n) (m : Nat) :
    (indexes th s i (m+1)).max? =
      if agrees th s i (m+1) * 2 > servers th then some (m+1) else (indexes th s i m).max? := by
  simp only [indexes, List.range'_1_concat, List.filter_append, Nat.add_comm 1 m]
  split <;> rename_i h
  · simp only [List.filter_cons, decide_eq_true h, ite_true, List.filter_nil]
    rw [List.max?_eq_some_iff]
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [List.mem_append, List.mem_filter, List.mem_range', List.mem_singleton,
      Nat.one_mul] at hb
    grind
  · simp [h]

def encodable (xs : List logEntry) := ∀ e ∈ xs, e.term < 2 ^ 64 ∧ e.value < 2 ^ 64

theorem chosen_eq (th : Config n) (s : Snapshot n) (i : Server n)
    (bounds : inBounds th s) (fit : encodable (logAt s i)) (m : Nat) :
    choose (input th s i) m = chosen th s i m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [choose, ih]
    simp only [majority]
    conv => rhs; rw [chosen, max_more]
    split <;> rename_i h
    · change (if ((logAt s i).map encodeEntry)[m]?.map Prod.fst = some (word (term s i))
          then m+1 else committed s i) =
        if (logAt s i)[m]?.map logEntry.term = some (term s i) then m+1 else committed s i
      rw [List.getElem?_map]
      cases he : (logAt s i)[m]? with
      | none => rfl
      | some x =>
        have ok := (fit x (List.mem_of_getElem? he)).1
        have small : term s i < 2^64 := Nat.lt_trans ((bound_iff th s).mp bounds i) (by decide)
        simp only [Option.map_some, encodeEntry, Option.some.injEq, word, ← BitVec.toNat_inj,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt ok, Nat.mod_eq_of_lt small]
    · rfl

theorem changed_iff (xs ys : List Entry) :
    changed xs ys = true ↔ ∃ j, j < xs.length ∧ xs[j]? ≠ ys[j]? := by
  induction xs generalizing ys with
  | nil => simp [changed]
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨fun _ => ⟨0, by simp⟩, fun _ => rfl⟩
    | cons y ys =>
      rw [changed]
      split
      · subst y
        rw [ih]
        constructor
        · rintro ⟨j,h,e⟩
          exact ⟨j+1, by simpa [e]⟩
        · rintro ⟨_ | j,h,e⟩
          · simp at e
          · exact ⟨j, by simpa using h, by simpa using e⟩
      · rename_i e
        exact ⟨fun _ => ⟨0, by simp [e]⟩, fun _ => rfl⟩

theorem decode_log (xs : List logEntry) (fit : encodable xs) :
    (xs.map encodeEntry).map decodeEntry = xs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id xs]
  apply List.map_congr_left
  intro e he
  have ⟨a,b⟩ := fit e he
  simp [decodeEntry, encodeEntry, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]

theorem altered_eq (xs ys : List logEntry) (k : Nat)
    (a : encodable xs) (b : encodable ys) (short : ys.length ≤ k) :
    changed (xs.map encodeEntry) (ys.map encodeEntry) = altered xs ys k := by
  have iff (j : Nat) : (xs.map encodeEntry)[j]? = (ys.map encodeEntry)[j]? ↔ xs[j]? = ys[j]? := by
    constructor
    · intro h
      have hh := congrArg (Option.map decodeEntry) h
      rw [← List.getElem?_map, ← List.getElem?_map, decode_log _ a, decode_log _ b] at hh
      exact hh
    · simp only [List.getElem?_map]; exact congrArg _
  rw [Bool.eq_iff_iff, changed_iff, altered, decide_eq_true_eq]
  simp only [List.length_map, ne_eq, iff]
  exact ⟨Or.inr, fun h => h.elim (fun lt =>
    ⟨k, lt, by rw [List.getElem?_eq_getElem lt, List.getElem?_eq_none short]; simp⟩) id⟩

def outcomes (th : Config n) (s : Snapshot n) (i : Server n) (r : W × W) : Outcomes n :=
  if r.1 = 0 then []
  else if r.1 = 3 then error th s
  else good th s i r.2.toNat (r.1 == 2)

theorem successors (th : Config n) (s : Snapshot n) (i : Server n)
    (bounds : inBounds th s) (fit : Fits (input th s i)) (logOK : encodable (logAt s i))
    (oldOK : encodable (old s)) :
    letI : LogSwitch := ⟨false⟩
    outcomes th s i (result (input th s i)) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (.AdvanceCommitIndex i) th s := by
  change _ = run th s i
  rw [extracted_eq, result]
  have leader : (input th s i).role = 2 ↔ role s i = .Leader := by
    change encode (role s i) = 2 ↔ _
    cases role s i <;> decide
  simp only [leader]
  split
  case isFalse => rfl
  have len : (input th s i).entries.length = (logAt s i).length := List.length_map _
  have cap := choose_fit _ fit
  rw [len, chosen_eq _ _ _ bounds logOK] at cap ⊢
  let k := chosen th s i (logAt s i).length
  have converted : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold k; omega)]
  have history_eq : history (input th s i) k = (commitLog s i k).map encodeEntry := by
    unfold history commitLog
    change (if k > 1 then ((logAt s i).map encodeEntry).take k else []) = _
    split <;> simp
  have same : changed (input th s i).old (history (input th s i) k) =
      altered (old s) (commitLog s i k) k := by
    rw [history_eq]
    refine altered_eq _ _ _ oldOK ?_ ?_
    · intro e he
      unfold commitLog at he
      split at he
      · exact logOK e (List.mem_of_mem_take he)
      · contradiction
    · unfold commitLog; split <;> simp; omega
  change outcomes th s i (finish (input th s i) k) =
    if k ≤ 1 ∨ k ≤ (logAt s i).length then
      good th s i k (altered (old s) (commitLog s i k) k) else error th s
  rw [finish, len, same]
  split
  · rw [ite_eq_right (by omega : ¬ (k ≤ 1 ∨ k ≤ (logAt s i).length))]
    rfl
  · rw [ite_eq_left (by omega : k ≤ 1 ∨ k ≤ (logAt s i).length)]
    cases h : altered (old s) (commitLog s i k) k <;>
      simp [outcomes, converted]

end RaftCommit
