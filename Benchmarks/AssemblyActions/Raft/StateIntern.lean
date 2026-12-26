module

public import StateStorage
public import InternTable

@[expose] public section

namespace RaftWords
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Stored (n : Nat) where
  ptr : W
  id : W
  state : Snapshot n

variable {n : Nat} [NeZero n]

def node (x : Stored n) : Snapshots.Node := ⟨x.ptr, x.id, key x.state⟩

/-- Look up a Veil state directly in the sequence of adopted snapshots. -/
def lookupState (s : Snapshot n) : List (Stored n) → Option (Stored n)
  | [] => none
  | x :: xs => if s = x.state then some x else lookupState s xs

def identifier (d : Snapshots.Table) (xs : List (Stored n)) (s : Snapshot n) : W :=
  match lookupState s xs with
  | some x => x.id
  | none => if d.next = d.stop then 0 else d.next

def after (d : Snapshots.Table) (bs : List W) (xs : List (Stored n)) (free : List W)
    (p link old : W) (s : Snapshot n) :=
  if lookupState s xs = none ∧ d.next ≠ d.stop then
    Snapshots.tableAt (Snapshots.next d) bs ((⟨p, d.next, s⟩ :: xs).map node) free.tail
  else Snapshots.staged d bs (xs.map node) free p link old (key s)

theorem lookup_eq (s : Snapshot n) (xs : List (Stored n)) :
    Snapshots.search (key s) (xs.map node) = (lookupState s xs).map node := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, Snapshots.search, lookupState, ih]
    have eq : key s = (node x).data ↔ s = x.state := key_eq _ _
    simp only [eq]
    split <;> rfl

theorem identifier_eq (d : Snapshots.Table) (xs : List (Stored n)) (s : Snapshot n) :
    Snapshots.answer d (xs.map node) (key s) = identifier d xs s := by
  rw [Snapshots.answer, lookup_eq, identifier]
  cases lookupState s xs <;> rfl

theorem after_eq (d : Snapshots.Table) (bs : List W) (xs : List (Stored n)) (free : List W)
    (p link old : W) (s : Snapshot n) :
    Snapshots.after d bs (xs.map node) free p link old (key s) = after d bs xs free p link old s := by
  rw [Snapshots.after, lookup_eq, after]
  simp [Snapshots.newNode, node]

end RaftWords
