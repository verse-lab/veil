module

public import History
public import GatherModel
import all Examples.TLA.Raft

@[expose] public section

namespace RaftHistory
open Veil Raft RaftTimeout GenericLace.Native
open RaftCommit (word)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Log := List logEntry

def raw (xs : Log) : Key := xs.flatMap fun e => [e.term, e.value]

private theorem pair (x y : logEntry) :
    compare x y = (compare x.term y.term).then (compare x.value y.value) := by
  cases x; cases y
  simp [compare, instOrdLogEntry.ord]

theorem compare_raw (xs ys : Log) : compare (raw xs) (raw ys) = compare xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change compare (x.term :: x.value :: raw xs) (y.term :: y.value :: raw ys) = _
      rw [List.compare_cons_cons, List.compare_cons_cons, ih, List.compare_cons_cons,
        pair, Ordering.then_assoc]

def insert (q : Log) (xs : List Log) (out : W × W) : List Log :=
  if out.1 = 0 then xs
  else
    let i := xs.length - out.2.toNat
    xs.take i ++ q :: xs.drop i

theorem inserted (q : Log) (xs : List Log) (len : xs.length < 2 ^ 64) :
    insert q xs (answer (find (raw q) (xs.map raw))) = OrdList.sortedInsertNoDup q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at len
    rw [List.map_cons, find, compare_raw, OrdList.sortedInsertNoDup]
    cases h : compare q x with
    | lt => simp [insert, answer, word, Nat.mod_eq_of_lt len]
    | eq => simp [insert, answer]
    | gt =>
      have bound := suffix (raw q) (xs.map raw)
      rw [List.length_map] at bound
      let k := (find (raw q) (xs.map raw)).2
      have small : k < 2^64 := by unfold k; omega
      have eq : xs.length + 1 - k = (xs.length - k) + 1 := by unfold k; omega
      rw [← ih (by omega)]
      unfold k at small eq
      simp only [insert, answer, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
        List.length_cons, eq, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      split <;> simp

variable {n : Nat} [NeZero n]

def seenLogs (th : Config n) (s : Snapshot n) : List Log :=
  (th.Server : Members n).val.map (fun i => FinmapLike.get s.log i)

omit [NeZero n] in
theorem union (th : Config n) (s : Snapshot n) :
    ((seenLogs th s).foldl (fun (acc : Logs) log => TSet.insert log acc) s.allLogs) =
      RaftGather.history th s := by
  have membership (xs : List Log) (acc : Logs) (x : Log) :
      x ∈ (xs.foldl (fun (a : Logs) log => TSet.insert log a) acc).val ↔
        x ∈ acc.val ∨ x ∈ xs := by
    induction xs generalizing acc with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, ih]
      change x ∈ OrdList.sortedInsertNoDup y acc.val ∨ x ∈ ys ↔ _
      rw [OrdList.sortedInsertNoDup_mem, List.mem_cons]
      grind
  have same (x : Log) :
      x ∈ ((seenLogs th s).foldl (fun (a : Logs) log => TSet.insert log a) s.allLogs).val ↔
        x ∈ (RaftGather.history th s).val := by
    rw [membership]
    change _ ↔ x ∈ OrdList.sortedMergeNoDup (s.allLogs : Logs).val
      (OrdList.ofList.inner (seenLogs th s))
    rw [OrdList.sortedMergeNoDup_mem, (OrdList.ofList.inner_spec _).2]
  apply OrdList.ext
  exact (OrdList.mem_contains_then_is_sublist _ _ (Subtype.property _) (Subtype.property _)
    (fun x => (same x).mp)).eq_of_length_le
      (OrdList.mem_contains_then_is_sublist _ _ (Subtype.property _) (Subtype.property _)
        (fun x => (same x).mpr)).length_le

end RaftHistory
