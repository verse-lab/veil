module

public import Initialize
public import RowsModel
public import ValidateModel

@[expose] public section

namespace RaftInitialize
open Veil Raft RaftTimeout RaftRows GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def fill {α : Type} (a : ArrayAsFinmap (Server n) α) (x : α) :=
  List.foldl (fun a i => FinmapLike.insert i x a) a (Enumeration.allValues (α := Server n))

def fillBoth (a : ArrayAsFinmap (Server n × Server n) Nat) (x : Nat) :=
  List.foldl (fun a i =>
    List.foldl (fun a j => FinmapLike.insert (i,j) x a) a (Enumeration.allValues (α := Server n)))
    a (Enumeration.allValues (α := Server n))

def initial (n : Nat) [NeZero n] : Snapshot n :=
  let b : Snapshot n := default
  { messages := (TMap.empty (Message (Server n)) Nat : Messages n)
    elections := (TSet.empty : Elections n)
    allLogs := (TSet.empty : Logs)
    voterLog := fill b.voterLog (TMap.empty (Server n) (List logEntry) : Voters n)
    currentTerm := fill b.currentTerm (1 : Nat)
    state := fill b.state serverStates_IndT.Follower
    votedFor := fill b.votedFor (none : Option (Server n))
    votesSent := fill b.votesSent false
    votesGranted := fill b.votesGranted (TSet.empty : Members n)
    nextIndex := fillBoth b.nextIndex 1
    matchIndex := fillBoth b.matchIndex 0
    log := fill b.log ([] : List logEntry)
    commitIndex := fill b.commitIndex (0 : Nat)
    clientRequests := 1
    committedLog := ([] : List logEntry)
    committedLogDecrease := false }

theorem initStates (th : Config n) :
    letI : LogSwitch := ⟨false⟩
    (Raft.enumerableTransitionSystem (Server n) (Members n) serverStates_IndT
      (Messages n) (Voters n) (Elections n) Logs th).initStates = [initial n] := by
  rfl

omit [NeZero n] in
theorem getFill {α : Type} (a : ArrayAsFinmap (Server n) α) (x : α) (i : Server n) :
    FinmapLike.get (fill a x) i = x := by
  suffices ∀ xs : List (Server n), ∀ b : ArrayAsFinmap (Server n) α,
      FinmapLike.get (List.foldl (fun m j => FinmapLike.insert j x m) b xs) i =
        if i ∈ xs then x else FinmapLike.get b i by
    simpa [Enumeration.complete, fill] using this Enumeration.allValues a
  intro xs
  induction xs with
  | nil => simp
  | cons j xs ih =>
    intro b
    rw [List.foldl_cons, ih, LawfulFinmapLike.insert_get]
    simp only [List.mem_cons]
    · grind
    · infer_instance

omit [NeZero n] in
theorem getBoth (a : ArrayAsFinmap (Server n × Server n) Nat) (x : Nat) (i j : Server n) :
    FinmapLike.get (fillBoth a x) (i,j) = x := by
  suffices ∀ xs : List (Server n), ∀ b : ArrayAsFinmap (Server n × Server n) Nat,
      FinmapLike.get (List.foldl (fun m l =>
        List.foldl (fun u k => FinmapLike.insert (l,k) x u) m (Enumeration.allValues (α := Server n)))
        b xs) (i,j) = if i ∈ xs then x else FinmapLike.get b (i,j) by
    simpa [Enumeration.complete, fillBoth] using this Enumeration.allValues a
  intro xs
  induction xs with
  | nil => simp
  | cons l xs ih =>
    intro b
    rw [List.foldl_cons, ih, RaftRows.get_fill]
    simp only [List.mem_cons]
    grind

/-- The first block holds the history bit, request count, decrease bit
and references to the messages, elections, history, committed log and logs.
Each zero reference denotes an empty field. -/
def decode (th : Config n) (b : Snapshot n) (header : Row) (rows : Server n → Row) : Snapshot n :=
  let base : Snapshot n :=
    { b with
      clientRequests := header.term.toNat
      committedLogDecrease := header.vote != 0
      messages := if header.sent = 0 then TMap.empty (Message (Server n)) Nat else b.messages
      elections := if header.grants = 0 then (TSet.empty : Elections n) else b.elections
      allLogs := if header.voterLog = 0 then (TSet.empty : Logs) else b.allLogs
      committedLog := if header.commit = 0 then ([] : List logEntry) else b.committedLog
      log := if header.replication = 0 then field fun (_ : Server n) => ([] : List logEntry)
             else b.log }
  RaftRows.snapshot th base ⟨header.role, rows⟩

theorem decoded (th : Config n) (b : Snapshot n) :
    decode th b blank (fun _ => blank) = initial n := by
  unfold decode RaftRows.snapshot initial
  dsimp only
  congr 1
  all_goals first | rfl | apply field_ext
  all_goals intro j
  case e_nextIndex =>
    change Server n × Server n at j
    rcases j with ⟨i,j⟩
    rw [getBoth]
    simp [get_field, blank]
  case e_matchIndex =>
    change Server n × Server n at j
    rcases j with ⟨i,j⟩
    rw [getBoth]
    simp [get_field, blank]
  all_goals rw [getFill]
  all_goals simp [get_field, blank, asRole]

theorem exact_initial (th : Config n) (b : Snapshot n) :
    letI : LogSwitch := ⟨false⟩
    [decode th b blank (fun _ => blank)] =
      (Raft.enumerableTransitionSystem (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs th).initStates := by
  rw [decoded, initStates]

end RaftInitialize
