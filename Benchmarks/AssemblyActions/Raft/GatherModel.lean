module

public import Gather
public import StateRead
public import PacketsModel

/-! Slices to materialize from the original read-only fields and the
machine output. The header's allLogs union is the same for every enabled
action of one source snapshot. It uses only pre-step logs. -/

@[expose] public section

namespace RaftGather
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def slices (h : RaftWords.Header n) (r : Server n → RaftWords.Row n) : Parts :=
  let global := (RaftWords.headerCode n).put h
  let rows := List.ofFn fun i => (RaftWords.serverCode n).put (r i)
  (global.fields :: rows.map RaftWords.Tape.fields) ++
    (global.payload :: rows.map RaftWords.Tape.payload)

private theorem flat (xs : List RaftWords.Tape) :
    xs.foldr RaftWords.Tape.join ⟨[], []⟩ =
      ⟨(xs.map RaftWords.Tape.fields).flatten, (xs.map RaftWords.Tape.payload).flatten⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, RaftWords.Tape.join]

theorem assemble (s : Snapshot n) :
    (slices (RaftWords.header s) (RaftWords.server s)).flatten = RaftWords.key s := by
  simp only [slices, List.flatten_append, List.flatten_cons, RaftWords.key, RaftWords.snapshot,
    RaftWords.Codec.words, RaftWords.Codec.via, RaftWords.Codec.pair, RaftWords.Codec.vector,
    RaftWords.Tape.flat, RaftWords.Tape.join, flat]

def history (th : Config n) (s : Snapshot n) : Logs :=
  TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))

def header (s : Snapshot n) (msgs : Messages n) (logs : Logs) : RaftWords.Header n :=
  (0, s.clientRequests, s.committedLogDecrease, msgs, s.elections, logs, s.committedLog,
    fun j => FinmapLike.get s.log j)

def localFields (s : Snapshot n) (i : Server n) (x : RaftRows.Row) : RaftWords.Row n :=
  (RaftRows.asRole x.role, x.term.toNat,
    if x.vote = 0 then none else FinmapLike.get s.votedFor i,
    x.sent != 0,
    if x.grants = 0 then TSet.empty else FinmapLike.get s.votesGranted i,
    if x.voterLog = 0 then TMap.empty (Server n) (List logEntry) else FinmapLike.get s.voterLog i,
    if x.commit = 0 then 0 else FinmapLike.get s.commitIndex i,
    fun j => (if x.replication = 0 then 1 else FinmapLike.get s.nextIndex (i,j),
      if x.replication = 0 then 0 else FinmapLike.get s.matchIndex (i,j)))

def localParts (th : Config n) (s : Snapshot n) (t : RaftRows.Table n) :=
  slices (header s s.messages (if t.includeLogs = 0 then s.allLogs else history th s))
    (fun i => localFields s i (t.rows i))

theorem local_key (th : Config n) (s : Snapshot n) (t : RaftRows.Table n) :
    (localParts th s t).flatten = RaftWords.key (RaftRows.snapshot th s t) := by
  rw [← assemble]
  unfold localParts
  congr 2
  funext i
  simp only [RaftWords.server, localFields, RaftRows.snapshot, term, role, RaftRows.get_field]

def packetParts (th : Config n) (s : Snapshot n) (m : Packet n) (count : W) :=
  slices (header s (TMap.insert m count.toNat (s.messages : Messages n)) (history th s))
    (RaftWords.server s)

theorem packet_key (th : Config n) (s : Snapshot n) (m : Packet n) (count : W) :
    (packetParts th s m count).flatten =
      RaftWords.key (bagState th s (TMap.insert m count.toNat (s.messages : Messages n))) := by
  rw [← assemble]
  rfl

end RaftGather
