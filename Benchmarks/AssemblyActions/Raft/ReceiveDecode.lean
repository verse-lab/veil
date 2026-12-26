module

public import Receive
public import ReceiveEffects

/-! The policy delta and its payload suffice to reconstruct all actions
of Raft.Receive, in the same order as the original message bag. -/

@[expose] public section

namespace RaftReceive
open Veil Raft RaftTimeout GenericLace.Native
open RaftCommit (word)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def kind : MsgType → Nat
  | .RequestVoteRequest => 0
  | .RequestVoteResponse => 1
  | .AppendEntriesRequest => 2
  | .AppendEntriesResponse => 3

def asNat : serverStates_IndT → Nat
  | .Follower => 0
  | .Candidate => 1
  | .Leader => 2

def idOf (v : Option (Server n)) : Nat := v.elim 0 (fun i => i.val+1)
def termOf (e : Option logEntry) := (e.map logEntry.term).getD 0

def input (s : Snapshot n) (m : Packet n) : Data :=
  let xs := logAt s m
  { count := (lookup s m).getD 0
    kind := kind m.mtype, sent := m.mterm, sender := m.msource.val+1
    last := m.mlastLogTerm, index := m.mlastLogIndex, grant := m.mvoteGranted.toNat
    prev := m.mprevLogIndex, prior := m.mprevLogTerm, entries := m.mentries.length
    first := termOf m.mentries.head?, committed := m.mcommitIndex
    success := m.msuccess.toNat, matched := m.mmatchIndex
    current := termAt s m, role := asNat (role s m.mdest), size := xs.length
    tail := LastTerm xs, voted := idOf (voted s m), known := (present s m).toNat
    commit := committed s m, next := next s m
    before := termOf xs[m.mprevLogIndex-1]?, after := termOf xs[m.mprevLogIndex]? }

def decode (th : Config n) (s : Snapshot n) (m : Packet n) (out : W × W) : Outcomes n :=
  match out.1.toNat with
  | 1 => upgrade th s m
  | 2 => discard th s m
  | 3 => answerVote th s m false
  | 4 => answerVote th s m true
  | 5 => noteVote th s m false
  | 6 => noteVote th s m true
  | 7 => answerAppend th s m false 0
  | 8 => follow th s m
  | 9 => answerAppend th s m true out.2.toNat
  | 10 => trim th s m
  | 11 => extend th s m
  | 12 => updatePeer th s m true out.2.toNat
  | 13 => updatePeer th s m false out.2.toNat
  | _ => []

abbrev decoded (th : Config n) (s : Snapshot n) (m : Packet n) (r : Policy.Delta) :=
  decode th s m (words r)

private theorem ballot (a : Option (Server n)) (i : Server n) :
    (idOf a = 0 ∨ idOf a = i.val+1) ↔ a = none ∨ a = some i := by
  cases a <;> simp [idOf, Fin.val_inj]

private theorem voting (d : Data) :
    Policy.voteRequest d =
      if d.sent = d.current ∧ (d.tail < d.last ∨ d.last = d.tail ∧ d.size ≤ d.index) ∧
          (d.voted = 0 ∨ d.voted = d.sender) then Policy.grant else Policy.deny := by
  unfold Policy.voteRequest Policy.upToDate Policy.equalTerm Policy.lengthOk Policy.candidate
    Policy.sameVote
  grind

theorem voteRequest_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (h : m.mterm ≤ termAt s m) :
    decoded th s m (Policy.voteRequest (input s m)) = voteReq th s m := by
  rw [voteReq_eq _ _ _ h, voting]
  have yes : approve s m = true ↔ (input s m).sent = (input s m).current ∧
      ((input s m).tail < (input s m).last ∨ (input s m).last = (input s m).tail ∧
      (input s m).size ≤ (input s m).index) ∧
      ((input s m).voted = 0 ∨ (input s m).voted = (input s m).sender) := by
    simp only [input, approve, decide_eq_true_eq, ballot]
  simp only [← yes]
  cases approve s m <;> rfl

theorem voteResponse_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (h : m.mterm ≤ termAt s m) :
    decoded th s m (Policy.voteResponse (input s m)) =
      if m.mterm < termAt s m then discard th s m else voteResp th s m := by
  simp only [Policy.voteResponse, Policy.receivedVote, Policy.tally, input]
  by_cases lt : m.mterm < termAt s m <;> simp only [lt, ite_true, ite_false]
  · rfl
  rw [voteResp_eq th s m (by omega)]
  by_cases voted : m.mvoteGranted = true
  · simp only [voted, ite_true]
    by_cases hr : present s m = true
    · simp only [hr]; rfl
    · simp only [Bool.not_eq_true _ |>.mp hr]; rfl
  · simp only [Bool.not_eq_true _ |>.mp voted]; rfl

theorem appendResponse_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (h : m.mterm ≤ termAt s m) (fit : Fits (input s m)) :
    decoded th s m (Policy.appendResponse (input s m)) =
      if m.mterm < termAt s m then discard th s m else appendResp th s m := by
  have bound : next s m < 2 ^ 63 := fit.next
  have matched : m.mmatchIndex < 2 ^ 63 := fit.matched
  simp only [Policy.appendResponse, Policy.response, Policy.retryIndex, Policy.ack,
    Policy.retry, input]
  by_cases lt : m.mterm < termAt s m <;> simp only [lt, ite_true, ite_false]
  · rfl
  rw [appendResp_eq th s m (by omega)]
  by_cases ok : m.msuccess = false
  · simp only [ok, Bool.toNat_false, ite_true, Bool.false_eq_true, ite_false]
    by_cases h : next s m < 2 <;> simp only [h, ite_true, ite_false]
    · rw [Nat.max_eq_right (by omega : next s m - 1 ≤ 1)]; rfl
    · rw [Nat.max_eq_left (by omega : 1 ≤ next s m - 1)]
      change updatePeer th s m false (word (next s m - 1)).toNat = _
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · have yes : m.msuccess = true := by cases h : m.msuccess <;> simp_all
    simp only [yes, ite_true]
    change updatePeer th s m true (word (m.mmatchIndex+1)).toNat = _
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem already_eq (th : Config n) (s : Snapshot n) (m : Packet n) (fit : Fits (input s m)) :
    decoded th s m (Policy.already (input s m)) =
      if m.mcommitIndex = committed s m then answerAppend th s m true (m.mprevLogIndex + m.mentries.length)
      else [] := by
  have bound : m.mprevLogIndex < 2 ^ 63 := fit.prev
  have size : m.mentries.length < 2 ^ 63 := fit.entries
  simp only [Policy.already, Policy.confirm, input]
  by_cases same : m.mcommitIndex = committed s m <;> simp only [same, ite_true, ite_false]
  · change answerAppend th s m true (word (m.mprevLogIndex+m.mentries.length)).toNat = _
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rfl


theorem accept_eq (th : Config n) (s : Snapshot n) (m : Packet n) (fit : Fits (input s m)) :
    decoded th s m (Policy.accept (input s m)) = accepted th s m := by
  let d := input s m
  have empty : d.entries = 0 ↔ m.mentries = [] := List.length_eq_zero_iff
  have short : d.prev < d.size ↔ (logAt s m).length ≥ m.mprevLogIndex + 1 := Iff.rfl
  change decoded th s m (Policy.accept d) = _
  unfold accepted
  by_cases em : m.mentries = []
  · rw [Policy.accept, ite_eq_left (empty.mpr em), ite_eq_left (show applied s m from Or.inl em)]
    exact already_eq _ _ _ fit
  rw [Policy.accept, ite_eq_right (mt empty.mp em), Policy.compareEntry]
  by_cases lt : d.prev < d.size
  · have long := short.mp lt
    have same : d.after = d.first ↔
        (logAt s m)[m.mprevLogIndex+1-1]?.map logEntry.term = m.mentries.head?.map logEntry.term := by
      change termOf (logAt s m)[m.mprevLogIndex]? = termOf m.mentries.head? ↔ _
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem long]
      cases he : m.mentries
      · contradiction
      · simp [termOf]
    rw [ite_eq_left lt, Policy.sameEntry]
    by_cases eq : d.after = d.first
    · have enabled : applied s m := Or.inr ⟨em, long, same.mp eq⟩
      rw [ite_eq_left eq, ite_eq_left enabled]
      exact already_eq _ _ _ fit
    · have off : ¬ applied s m := fun a => ((mt same.mpr eq) (a.resolve_left em).2.2)
      have conflict : differs s m := ⟨em, long, mt same.mpr eq⟩
      rw [ite_eq_right eq, ite_eq_right off, ite_eq_left conflict]
      rfl
  · have neg := mt short.mpr lt
    have off : ¬applied s m := fun a => neg (a.resolve_left em).2.1
    have ok : ¬differs s m := fun a => neg a.2.1
    rw [ite_eq_right lt, ite_eq_right off, ite_eq_right ok, Policy.append]
    change decoded th s m (if (logAt s m).length = m.mprevLogIndex then _ else _) = _
    by_cases eq : (logAt s m).length = m.mprevLogIndex <;>
      simp only [eq, em, not_false_eq_true, ne_eq, true_and, ite_true, ite_false] <;> rfl

omit [NeZero n] in
theorem follower_eq (s : Snapshot n) (m : Packet n) :
    Policy.follower (input s m) =
      if logOk s m then Policy.accept (input s m) else Policy.reject := by
  let d := input s m
  change Policy.follower d = if logOk s m then Policy.accept d else Policy.reject
  have ok : logOk s m = true ↔ d.prev = 0 ∨ (d.prev ≠ 0 ∧ ¬d.size < d.prev ∧ d.before = d.prior) := by
    simp only [logOk, decide_eq_true_eq]
    change _ ↔ m.mprevLogIndex = 0 ∨
      (m.mprevLogIndex ≠ 0 ∧ ¬(logAt s m).length < m.mprevLogIndex ∧
        termOf (logAt s m)[m.mprevLogIndex-1]? = m.mprevLogTerm)
    by_cases zero : m.mprevLogIndex = 0
    · simp [zero]
    by_cases bound : m.mprevLogIndex ≤ (logAt s m).length
    · have lt : m.mprevLogIndex - 1 < (logAt s m).length := by omega
      simp [zero, bound, show 0 < m.mprevLogIndex by omega, List.getElem?_eq_getElem lt, termOf]
    · simp [zero, bound]
  simp only [Policy.follower, Policy.checkPrev, Policy.previous, ok]
  grind

theorem appendRequest_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (h : m.mterm ≤ termAt s m) (fit : Fits (input s m)) :
    decoded th s m (Policy.appendRequest (input s m)) = appendReq th s m := by
  rw [appendReq_eq th s m h, handleAppend, Policy.appendRequest]
  have lt : (input s m).sent < (input s m).current ↔ m.mterm < termAt s m := Iff.rfl
  by_cases stale : m.mterm < termAt s m
  · simp only [lt, stale, ite_true, true_or]; rfl
  have eq : m.mterm = termAt s m := by omega
  have r : (input s m).role = asNat (role s m.mdest) := rfl
  rw [ite_eq_right (mt lt.mp stale), Policy.process, Policy.notFollower, follower_eq]
  cases hr : role s m.mdest <;>
    simp only [r, hr, asNat, eq, Nat.lt_irrefl, false_or, true_and, false_and,
      reduceCtorEq, ite_false, ite_true]
  · by_cases ok : logOk s m = true
    · simp only [ok, not_true_eq_false, ite_true, ite_false]
      exact accept_eq _ _ _ fit
    · simp only [ok]; rfl
  · rfl
  · rfl


theorem deliver_eq (th : Config n) (s : Snapshot n) (m : Packet n)
    (fit : Fits (input s m)) :
    decoded th s m (Policy.deliver (input s m)) = dispatch th s m := by
  rw [dispatch, Policy.deliver]
  have lt : (input s m).current < (input s m).sent ↔ m.mterm > term s m.mdest := Iff.rfl
  by_cases newer : m.mterm > term s m.mdest
  · rw [ite_eq_left newer, ite_eq_left (lt.mpr newer)]; rfl
  have bound : m.mterm ≤ termAt s m := Nat.le_of_not_gt newer
  rw [ite_eq_right newer, ite_eq_right (mt lt.mp newer)]
  have k : (input s m).kind = kind m.mtype := rfl
  cases hm : m.mtype <;>
    simp only [Policy.dispatch, Policy.other, Policy.appendRPC, k, hm, kind,
      reduceCtorEq, ite_false, ite_true]
  · exact voteRequest_eq _ _ _ bound
  · exact voteResponse_eq _ _ _ bound
  · exact appendRequest_eq _ _ _ bound fit
  · exact appendResponse_eq _ _ _ bound fit

theorem single (th : Config n) (s : Snapshot n) (m : Packet n) (fit : Fits (input s m)) :
    decoded th s m (Policy.run (input s m)) =
      if (lookup s m).getD 0 > 0 then dispatch th s m else [] := by
  rw [Policy.run]
  have count : (input s m).count = (lookup s m).getD 0 := rfl
  by_cases empty : (input s m).count = 0
  · rw [ite_eq_left empty, ite_eq_right (by omega : ¬ (lookup s m).getD 0 > 0)]
    rfl
  rw [ite_eq_right empty, ite_eq_left (by omega : (lookup s m).getD 0 > 0)]
  exact deliver_eq _ _ _ fit

def outcomes (th : Config n) (s : Snapshot n) (out : Packet n → W × W) : Outcomes n :=
  (packets s).flatMap (fun m => decode th s m (out m))

private theorem select {α β : Type} (xs : List α) (p : α → Bool) (out : α → List β) :
    (xs.attach.filter (fun x => p x.val)).flatMap (fun x => out x.val) =
      xs.flatMap (fun x => if p x then out x else []) := by
  have move {δ : Type} (ys : List δ) (f : δ → α) :
      (ys.filter (fun x => p (f x))).flatMap (fun x => out (f x)) =
        (ys.map f).flatMap (fun x => if p x then out x else []) := by
    induction ys with
    | nil => rfl
    | cons h t ih =>
      cases e : p (f h) <;> simp [e, ih]
  rw [move xs.attach Subtype.val, List.attach_map_subtype_val]

theorem successors (th : Config n) (s : Snapshot n) (fits : ∀ m ∈ packets s, Fits (input s m)) :
    letI : LogSwitch := ⟨false⟩
    outcomes th s (fun m => words (Policy.run (input s m))) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs .Receive th s := by
  change _ = run th s
  rw [extracted, select (packets s) (fun m => decide ((lookup s m).getD 0 > 0)) (dispatch th s)]
  unfold outcomes
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m hm
  simp only [decide_eq_true_eq]
  exact single _ _ _ (fits _ hm)

end RaftReceive
