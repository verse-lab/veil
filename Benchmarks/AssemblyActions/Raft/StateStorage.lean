module

public import StateInit
public import Intern
import all Kraken.Separation

@[expose] public section

namespace RaftWords
open Veil Raft RaftTimeout GenericLace.Native Std.ExtHashMap

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

theorem blocks_eq (p : W) (xs : List RaftRows.Row) :
    RaftInitialize.blocks p xs = wordsAt p (xs.flatMap block) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [RaftInitialize.blocks, ih]
    simp only [RaftRows.rowAt, List.flatMap_cons, block, List.cons_append, List.nil_append,
      wordsAt, sep_assoc, BitVec.add_assoc]
    rfl

theorem initial_size (n : Nat) [NeZero n] :
    Snapshots.bytes (key (RaftInitialize.initial n)) = BitVec.ofNat 64 ((n+1)*64) := by
  rw [Snapshots.bytes, serialized_initial]
  have len (xs : List RaftRows.Row) : (xs.flatMap block).length = xs.length * 8 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have h : (block x).length = 8 := rfl
      omega
  rw [len, List.length_replicate, Nat.mul_assoc]

theorem initial_layout (n : Nat) [NeZero n] (p : W) (R : Mem 64 → Prop) :
    RaftInitialize.blocks (p + 24) (List.replicate (n+1) RaftInitialize.blank) ⋆
        (wordAt p (BitVec.ofNat 64 ((n+1)*64)) ⋆ R) =
      Snapshots.dataAt p (key (RaftInitialize.initial n)) ⋆ R := by
  rw [blocks_eq, Snapshots.dataAt, initial_size, serialized_initial, sep_assoc, sep_comm_l]

/-- Even in a bucket with arbitrary collisions, a hit can only recover
the exact same logical state. -/
theorem hit {s t : Snapshot n} {xs : List Snapshots.Node} {x : Snapshots.Node}
    (found : Snapshots.search (key s) xs = some x) (stored : x.data = key t) :
    s = t :=
  (key_eq s t).mp ((Snapshots.search_found found).2.symm.trans stored)

theorem miss (s : Snapshot n) (xs : List Snapshots.Node) :
    Snapshots.search (key s) xs = none ↔
      ∀ x ∈ xs, ∀ t : Snapshot n, x.data = key t → s ≠ t := by
  rw [Snapshots.search_absent]
  constructor
  · intro absent x hx t stored eq
    exact absent x hx (eq.symm ▸ stored)
  · intro absent x hx stored
    exact absent x hx s stored rfl

end RaftWords
