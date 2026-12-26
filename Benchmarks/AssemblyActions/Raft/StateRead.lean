module

public import StateStorage
import all Kraken.Separation

@[expose] public section

namespace RaftWords
open Veil Raft RaftTimeout GenericLace.Native Std.ExtHashMap
open RaftCommit (word)

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def headerFields (s : Snapshot n) := ((headerCode n).put (header s)).fields
def serverFields (s : Snapshot n) (i : Server n) := ((serverCode n).put (server s i)).fields

/-- All header and row fields occupy one word. The variable-length payload
can still contain arbitrary values, including escaped naturals. -/
structure Compact (s : Snapshot n) : Prop where
  header : (headerFields s).length = 8
  rows : ∀ i, (serverFields s i).length = 8
  requests : (s.clientRequests : Nat) < 2 ^ 64 - 1
  terms : ∀ i, term s i < 2 ^ 64 - 1

private theorem fields (xs : List Tape) :
    (xs.foldr Tape.join ⟨[], []⟩).fields = xs.flatMap Tape.fields := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Tape.join, ih]

theorem split (s : Snapshot n) :
    ∃ tail, key s = headerFields s ++ (List.finRange n).flatMap (serverFields s) ++ tail := by
  refine ⟨((snapshot n).put s).payload, ?_⟩
  unfold key Codec.words Tape.flat
  congr 1
  change headerFields s ++
    ((Codec.vector n (serverCode n)).put (server s)).fields = _
  congr 1
  erw [← List.flatMap_map (g := Tape.fields) (f := fun i => (serverCode n).put (server s i))]
  simp only [Codec.vector, fields, List.finRange, List.map_ofFn, Function.comp_def]

private theorem small (a : Nat) (h : a < 2 ^ 64 - 1) : Codec.digits a = [word a] := by
  rw [Codec.digits, ite_eq_left h]

private theorem bit (b : Bool) : (bool.put b).fields = [RaftValidate.flag b] := by
  cases b <;> simp [bool, Codec.via, Codec.nat, RaftValidate.flag, small _ (by decide : 0 < 2^64-1),
    small _ (by decide : 1 < 2^64-1)]

theorem headerStart (s : Snapshot n) (fit : Compact s) :
    ∃ tail, headerFields s = 0 :: word s.clientRequests :: RaftValidate.flag (decrease s) :: tail := by
  simp only [headerFields, headerCode, header, Codec.pair, Tape.join, bit, Codec.nat,
    small _ fit.requests, small _ (by decide : 0 < 2^64-1), List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private theorem roleWord (r : serverStates_IndT) : (roleCode.put r).fields = [encode r] := by
  cases r <;> simp [roleCode, Codec.via, Codec.nat, RaftReceive.asNat, encode, word,
    small _ (by decide : 0 < 2^64-1), small _ (by decide : 1 < 2^64-1),
    small _ (by decide : 2 < 2^64-1)]

theorem serverStart (s : Snapshot n) (fit : Compact s) (i : Server n) :
    ∃ tail, serverFields s i = encode (role s i) :: word (term s i) :: tail := by
  simp only [serverFields, serverCode, server, Codec.pair, Tape.join, roleWord, Codec.nat,
    small _ (fit.terms i), List.cons_append, List.nil_append]
  exact ⟨_, rfl⟩

private theorem skipWords {m : Mem 64} {p : W} {R : Mem 64 → Prop} (xs ys : List W)
    (mem : (wordsAt p (xs ++ ys) ⋆ R) m) :
    ∃ F, (wordsAt (p + word (xs.length*8)) ys ⋆ F) m := by
  induction xs generalizing p R with
  | nil => exact ⟨R, by simpa [word] using mem⟩
  | cons x xs ih =>
    rw [List.cons_append, wordsAt, sep_assoc, sep_comm_l] at mem
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, word,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    exact ih mem

private theorem nextBlock {m : Mem 64} {p : W} {R : Mem 64 → Prop} (xs ys : List W)
    (len : xs.length = 8) (mem : (wordsAt p (xs ++ ys) ⋆ R) m) :
    ∃ F, (wordsAt (p + 64) ys ⋆ F) m := by
  have h := skipWords xs ys mem
  rw [len] at h
  exact h

private theorem readServers {m : Mem 64} {p : W} {R : Mem 64 → Prop} (s : Snapshot n)
    (fit : Compact s) (is : List (Server n)) (tail : List W)
    (mem : (wordsAt p (is.flatMap (serverFields s) ++ tail) ⋆ R) m) :
    RaftValidate.Read m p (is.map (RaftValidate.row s)) := by
  induction is generalizing p R with
  | nil => trivial
  | cons i is ih =>
    rw [List.flatMap_cons, List.append_assoc] at mem
    obtain ⟨F, rest⟩ := nextBlock _ _ (fit.rows i) mem
    obtain ⟨xs, eq⟩ := serverStart s fit i
    rw [eq, List.cons_append, List.cons_append, wordsAt, wordsAt, sep_assoc] at mem
    refine ⟨⟨_, mem⟩, ?_, ih rest⟩
    rw [sep_comm_l, sep_assoc] at mem
    exact ⟨_, mem⟩

theorem readKey {m : Mem 64} {p : W} {R : Mem 64 → Prop} (s : Snapshot n) (fit : Compact s)
    (mem : (wordsAt p (key s) ⋆ R) m) :
    Cell (p+16) (RaftValidate.flag (decrease s)) m ∧
      RaftValidate.Read m (p+64) (RaftValidate.rows s) := by
  obtain ⟨tail, eq⟩ := split s
  rw [eq, List.append_assoc] at mem
  obtain ⟨F, rest⟩ := nextBlock _ _ fit.header mem
  refine ⟨?_, readServers s fit _ tail rest⟩
  obtain ⟨xs, head⟩ := headerStart s fit
  rw [head, List.cons_append, List.cons_append, List.cons_append, wordsAt, wordsAt, wordsAt,
    sep_assoc, sep_comm_l, sep_assoc, sep_comm_l, sep_assoc, BitVec.add_assoc] at mem
  exact ⟨_, mem⟩

theorem initial_compact (n : Nat) [NeZero n] : Compact (RaftInitialize.initial n) := by
  constructor
  · rw [headerFields, blankHeader]; rfl
  · intro i
    rw [serverFields, blankServer]; rfl
  · show 1 < 2 ^ 64 - 1
    exact (by decide : (1 : Nat) < (2:Nat) ^ 64 - 1)
  · intro i
    simp only [term, RaftInitialize.initial, RaftInitialize.getFill]
    decide

end RaftWords
