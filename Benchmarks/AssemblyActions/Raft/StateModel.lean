module

public import StateWords
public import InitializeModel
public import ReceiveDecode

/-! A canonical snapshot for the shared word-array interner. No address,
allocation order or insertion order enters the key. Zero counts, including
the zero entries Raft retains in its bag, are stored like any other count.
A committed log, elections, voter histories and allLogs are part of equality. -/

@[expose] public section

namespace RaftWords
open Veil Raft RaftTimeout GenericLace.Native
open Codec

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

local infixr:60 " ×ₑ " => Codec.pair

def bool : Codec Bool := nat.via Bool.toNat (by intro a b; cases a <;> cases b <;> decide)

def idCode (n : Nat) : Codec (Server n) := nat.via Fin.val (fun _ _ => Fin.ext)

def roleCode : Codec serverStates_IndT :=
  nat.via RaftReceive.asNat (by intro a b; cases a <;> cases b <;> decide)

def voteCode (n : Nat) : Codec (Option (Server n)) :=
  nat.via RaftReceive.idOf (by
    intro a b; cases a <;> cases b <;> simp [RaftReceive.idOf, Option.elim, Fin.ext_iff])

def kind : Codec MsgType :=
  nat.via RaftReceive.kind (by intro a b; cases a <;> cases b <;> decide)

def entry : Codec logEntry :=
  (nat ×ₑ nat).via (fun e => (e.term, e.value))
    (by intro a b; cases a; cases b; simp)

def ordered {α : Type} [Ord α] (c : Codec α) : Codec (OrdList α) :=
  c.list.via (fun l => l.val) (fun _ _ => OrdList.ext)

def tree {α β : Type} [Ord α] [Std.TransOrd α] (c : Codec α) (d : Codec β) :
    Codec (Std.ExtTreeMap α β) :=
  (c ×ₑ d).list.via Std.ExtTreeMap.toList (fun _ _ => Std.ExtTreeMap.toList_inj.mp)

def message (n : Nat) : Codec (Message (Server n)) :=
  (kind ×ₑ nat ×ₑ idCode n ×ₑ idCode n ×ₑ nat ×ₑ nat ×ₑ bool ×ₑ entry.list ×ₑ nat ×ₑ nat ×ₑ
    entry.list ×ₑ nat ×ₑ bool ×ₑ nat).via
    (fun m => (m.mtype, m.mterm, m.msource, m.mdest, m.mlastLogTerm, m.mlastLogIndex,
      m.mvoteGranted, m.mlog, m.mprevLogIndex, m.mprevLogTerm, m.mentries, m.mcommitIndex,
      m.msuccess, m.mmatchIndex)) (by intro a b; cases a; cases b; simp)

def voters (n : Nat) : Codec (Voters n) := tree (idCode n) entry.list

def election (n : Nat) : Codec (Election (Server n) (Members n) (Voters n)) :=
  (nat ×ₑ idCode n ×ₑ entry.list ×ₑ ordered (idCode n) ×ₑ voters n).via
    (fun e => (e.eterm, e.eleader, e.elog, e.evotes, e.evoterLog))
    (by intro a b; cases a; cases b; simp)

abbrev Header (n : Nat) :=
  Nat × Nat × Bool × Messages n × Elections n × Logs × List logEntry × (Server n → List logEntry)

abbrev Row (n : Nat) :=
  serverStates_IndT × Nat × Option (Server n) × Bool × Members n × Voters n × Nat ×
    (Server n → Nat × Nat)

variable {n : Nat} [NeZero n]

def header (s : Snapshot n) : Header n :=
  (0, s.clientRequests, s.committedLogDecrease, s.messages, s.elections, s.allLogs,
    s.committedLog, fun i => FinmapLike.get s.log i)

def server (s : Snapshot n) (i : Server n) : Row n :=
  (role s i, term s i, FinmapLike.get s.votedFor i, FinmapLike.get s.votesSent i,
    FinmapLike.get s.votesGranted i, FinmapLike.get s.voterLog i, FinmapLike.get s.commitIndex i,
    fun j => (FinmapLike.get s.nextIndex (i,j), FinmapLike.get s.matchIndex (i,j)))

def headerCode (n : Nat) [NeZero n] : Codec (Header n) :=
  nat ×ₑ nat ×ₑ bool ×ₑ tree (message n) nat ×ₑ ordered (election n) ×ₑ ordered entry.list ×ₑ
    entry.list ×ₑ (vector n entry.list).optional (fun _ => [])

def serverCode (n : Nat) [NeZero n] : Codec (Row n) :=
  roleCode ×ₑ nat ×ₑ voteCode n ×ₑ bool ×ₑ ordered (idCode n) ×ₑ voters n ×ₑ nat ×ₑ
    (vector n (nat ×ₑ nat)).optional (fun _ => (1,0))

omit [NeZero n] in
theorem reconstruct (s t : Snapshot n) (h : (header s, server s) = (header t, server t)) : s = t := by
  obtain ⟨head, cur⟩ := Prod.mk.inj h
  simp only [header, Prod.mk.injEq, true_and] at head
  obtain ⟨client, decrease, msg, elect, all, committed, logs⟩ := head
  have eq (i : Server n) := congrFun cur i
  simp only [server, Prod.mk.injEq] at eq
  apply Raft.State.ext msg elect all
  · exact RaftRows.field_ext fun i => (eq i).2.1
  · exact RaftRows.field_ext fun i => (eq i).1
  · exact RaftRows.field_ext fun i => (eq i).2.2.1
  · exact client
  · exact RaftRows.field_ext fun i => congrFun logs i
  · exact RaftRows.field_ext fun i => (eq i).2.2.2.2.2.2.1
  · exact committed
  · exact decrease
  · exact RaftRows.field_ext fun i => (eq i).2.2.2.1
  · exact RaftRows.field_ext fun i => (eq i).2.2.2.2.1
  · exact RaftRows.field_ext fun i => (eq i).2.2.2.2.2.1
  · apply RaftRows.field_ext
    rintro ⟨i,j⟩
    exact (Prod.mk.inj (congrFun (eq i).2.2.2.2.2.2.2 j)).1
  · apply RaftRows.field_ext
    rintro ⟨i,j⟩
    exact (Prod.mk.inj (congrFun (eq i).2.2.2.2.2.2.2 j)).2

def snapshot (n : Nat) [NeZero n] : Codec (Snapshot n) :=
  (headerCode n ×ₑ vector n (serverCode n)).via (fun s => (header s, server s)) reconstruct

def key (s : Snapshot n) : List W := (snapshot n).words s

theorem key_eq (s t : Snapshot n) : key s = key t ↔ s = t :=
  ⟨(snapshot n).injective, congrArg key⟩

end RaftWords
