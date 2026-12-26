module

public import Rows
public import TimeoutModel

/-! Exact raw Raft successors, including the term-3 candidate produced before
Veil filters by its state constraint. The history flag denotes the lazy union
with the current logs, which both actions leave intact. -/

@[expose] public section

namespace RaftRows
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def field {α β : Type} [inst : FinEncodable α] (f : α → β) : ArrayAsFinmap α β :=
  ⟨Array.ofFn (fun j => f (inst.equiv.symm j)), by simp⟩

theorem get_field {α β : Type} [FinEncodable α] (f : α → β) (i : α) :
    FinmapLike.get (field f) i = f i := by
  simp [field, FinmapLike.get]

theorem field_ext {α β : Type} [inst : FinEncodable α] {a b : ArrayAsFinmap α β}
    (h : ∀ i, FinmapLike.get a i = FinmapLike.get b i) : a = b := by
  apply ArrayAsFinmap.ext
  apply Array.ext (a.property.symm.trans b.property)
  intro j hj _
  have lt := hj
  rw [← a.property] at lt
  specialize h (inst.equiv.symm ⟨j, lt⟩)
  simpa [FinmapLike.get] using h

variable {n : Nat} [NeZero n]

def pack (s : Snapshot n) : Table n := ⟨0, fun i =>
  ⟨encode (role s i), .ofNat 64 (term s i), 1,
    if FinmapLike.get s.votesSent i then 1 else 0, 1, 1,
    1, 1⟩⟩

def asRole (x : W) : serverStates_IndT :=
  if x = 1 then .Candidate else if x = 2 then .Leader else .Follower

/-- Interpret the rows against immutable backing fields. This decoder takes
neither an action nor a server argument. -/
def snapshot (th : Config n) (s : Snapshot n) (t : Table n) : Snapshot n :=
  { s with
    allLogs := if t.includeLogs = 0 then s.allLogs
      else TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    state := field fun j => asRole (t.rows j).role
    currentTerm := field fun j => (t.rows j).term.toNat
    votedFor := field fun j => if (t.rows j).vote = 0 then none else FinmapLike.get s.votedFor j
    votesSent := field fun j => (t.rows j).sent != 0
    votesGranted := field fun j =>
      if (t.rows j).grants = 0 then (TSet.empty : Members n) else FinmapLike.get s.votesGranted j
    voterLog := field fun j =>
      if (t.rows j).voterLog = 0 then (TMap.empty (Server n) (List logEntry) : Voters n)
      else FinmapLike.get s.voterLog j
    commitIndex := field fun j =>
      if (t.rows j).commit = 0 then 0 else FinmapLike.get s.commitIndex j
    nextIndex := field fun (j, k) =>
      if (t.rows j).replication = 0 then 1 else FinmapLike.get s.nextIndex (j, k)
    matchIndex := field fun (j, k) =>
      if (t.rows j).replication = 0 then 0 else FinmapLike.get s.matchIndex (j, k) }

structure Fits (s : Snapshot n) : Prop where
  terms : ∀ j, term s j + 1 < 2^64

omit [NeZero n] in
theorem get_fill (a : ArrayAsFinmap (Server n × Server n) Nat) (i : Server n)
    (v : Nat) (j k : Server n) :
    FinmapLike.get (List.foldl (fun m l => FinmapLike.insert (i,l) v m) a
      (Enumeration.allValues (α := Server n))) (j,k) =
        if i = j then v else FinmapLike.get a (j,k) := by
  suffices ∀ xs : List (Server n), ∀ b : ArrayAsFinmap (Server n × Server n) Nat,
      FinmapLike.get (List.foldl (fun m l => FinmapLike.insert (i,l) v m) b xs) (j,k) =
      if i = j ∧ k ∈ xs then v else FinmapLike.get b (j,k) by
    simpa [Enumeration.complete] using this Enumeration.allValues a
  intro xs
  induction xs with
  | nil => simp
  | cons l xs ih =>
    intro b
    rw [List.foldl_cons, ih, LawfulFinmapLike.insert_get]
    simp only [List.mem_cons, Prod.mk.injEq]
    · grind
    · infer_instance

def restart (th : Config n) (s : Snapshot n) (i : Server n) : Snapshot n :=
  { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    state := FinmapLike.insert i serverStates_IndT.Follower s.state
    votesSent := FinmapLike.insert i false s.votesSent
    votesGranted := FinmapLike.insert i (TSet.empty : Members n) s.votesGranted
    voterLog := FinmapLike.insert i (TMap.empty (Server n) (List logEntry) : Voters n) s.voterLog
    nextIndex := List.foldl (fun a j => FinmapLike.insert (i,j) 1 a)
      s.nextIndex (Enumeration.allValues (α := Server n))
    matchIndex := List.foldl (fun a j => FinmapLike.insert (i,j) 0 a)
      s.matchIndex (Enumeration.allValues (α := Server n))
    commitIndex := FinmapLike.insert i 0 s.commitIndex }

private theorem role_roundtrip (r : serverStates_IndT) : asRole (encode r) = r := by
  cases r <;> rfl

omit [NeZero n] in
theorem pack_snapshot (th : Config n) (s : Snapshot n) (h : Fits s) :
    snapshot th s (pack s) = s := by
  conv => rhs; rw [show s = Raft.State.mk s.messages s.elections s.allLogs s.currentTerm s.state
    s.votedFor s.clientRequests s.log s.commitIndex s.committedLog s.committedLogDecrease s.votesSent
    s.votesGranted s.voterLog s.nextIndex s.matchIndex from rfl]
  unfold snapshot
  congr 1
  all_goals first | rfl | apply field_ext
  all_goals intro j
  all_goals simp [get_field, pack, role_roundtrip,
    Nat.mod_eq_of_lt (Nat.lt_of_succ_lt (h.terms _))] <;> try rfl
  cases FinmapLike.get s.votesSent j <;> rfl

omit [NeZero n] in
private theorem unpack_restart (th : Config n) (s : Snapshot n) (i : Server n) (h : Fits s) :
    snapshot th s (change (pack s) i (Op.restart.successor ((pack s).rows i))) =
      restart th s i := by
  unfold snapshot restart
  congr 1
  all_goals first | rfl | apply field_ext
  all_goals intro j
  case e_nextIndex =>
    change Server n × Server n at j
    rcases j with ⟨j, k⟩
    rw [get_fill]
    by_cases e : i = j <;> simp [get_field, change, pack, Op.successor, e]
  case e_matchIndex =>
    change Server n × Server n at j
    rcases j with ⟨j, k⟩
    rw [get_fill]
    by_cases e : i = j <;> simp [get_field, change, pack, Op.successor, e]
  all_goals change Server n at j
  all_goals by_cases e : i = j
  all_goals simp [get_field, LawfulFinmapLike.insert_get, change, pack, Op.successor, e,
    role_roundtrip,
    Nat.mod_eq_of_lt (Nat.lt_of_succ_lt (h.terms _))] <;> try rfl
  all_goals cases FinmapLike.get s.votesSent j <;> rfl

omit [NeZero n] in
private theorem unpack_timeout (th : Config n) (s : Snapshot n) (i : Server n) (h : Fits s) :
    snapshot th s (change (pack s) i (Op.timeout.successor ((pack s).rows i))) =
      update th s i (term s i + 1) := by
  unfold snapshot update
  congr 1
  all_goals first | rfl | apply field_ext
  all_goals intro j
  case e_nextIndex =>
    change Server n × Server n at j
    rcases j with ⟨j, k⟩
    by_cases e : i = j <;> simp [get_field, change, pack, Op.successor, e]
  case e_matchIndex =>
    change Server n × Server n at j
    rcases j with ⟨j, k⟩
    by_cases e : i = j <;> simp [get_field, change, pack, Op.successor, e]
  all_goals change Server n at j
  all_goals by_cases e : i = j
  all_goals simp [get_field, LawfulFinmapLike.insert_get, change, pack, Op.successor, e,
    role_roundtrip, Nat.mod_eq_of_lt (h.terms _),
    Nat.mod_eq_of_lt (Nat.lt_of_succ_lt (h.terms _))] <;> try rfl
  all_goals cases FinmapLike.get s.votesSent j <;> rfl

abbrev Results (n : Nat) :=
  TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n)

def outcomes (th : Config n) (s : Snapshot n) (out : W × Table n) : Results n :=
  if out.1 = 0 then [] else [([], DivM.res (.ok (), snapshot th s out.2))]

def label (op : Op) (i : Server n) : Raft.Label (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs :=
  match op with
  | .restart => .Restart i
  | .timeout => .Timeout i

theorem successors (th : Config n) (s : Snapshot n) (i : Server n) (op : Op)
    (bounds : inBounds th s) :
    letI : LogSwitch := ⟨false⟩
    outcomes th s (step op (pack s) i) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (label op i) th s := by
  letI : LogSwitch := ⟨false⟩
  have fit : Fits s := ⟨fun j => by have := (bound_iff th s).mp bounds j; omega⟩
  cases op with
  | restart =>
    change ([([], DivM.res (.ok (), snapshot th s
      (change (pack s) i (Op.restart.successor ((pack s).rows i)))))] : Results n) = _
    rw [unpack_restart _ _ _ fit]
    rfl
  | timeout =>
    change _ = RaftTimeout.extracted th s i
    rw [extracted_eq]
    have active : Op.timeout.enabled ((pack s).rows i) = true ↔
        role s i = .Follower ∨ role s i = .Candidate := by
      change (encode (role s i) != 2) = true ↔ _
      cases role s i <;> decide
    simp only [step, active]
    split
    · change ([([], DivM.res (.ok (), snapshot th s
        (change (pack s) i (Op.timeout.successor ((pack s).rows i)))))] : Results n) = _
      rw [unpack_timeout _ _ _ fit]
    · rfl

end RaftRows
