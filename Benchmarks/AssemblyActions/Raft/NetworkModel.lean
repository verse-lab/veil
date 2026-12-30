module

public import TimeoutModel
public import NetworkWord

@[expose] public section

namespace RaftTimeout
open Veil Raft

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def dropExtracted (th : Config n) (s : Snapshot n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.DropMessage.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs th s

def duplicateExtracted (th : Config n) (s : Snapshot n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.DuplicateMessage.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs th s

abbrev Packet (n : Nat) := Message (Server n)

def packets (s : Snapshot n) : List (Packet n) := TMap.keys Nat (s.messages : Messages n)

def lookup (s : Snapshot n) (m : Packet n) : Option Nat := TMap.lookup m s.messages

def bagState (th : Config n) (s : Snapshot n) (new : Messages n) : Snapshot n :=
  { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    messages := new }

def bagSuccess (th : Config n) (s : Snapshot n) (new : Messages n) :
    TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n) :=
  [([], DivM.res (.ok (), bagState th s new))]

def discardMap (s : Snapshot n) (m : Packet n) : Messages n :=
  match lookup s m with
  | some k => TMap.insert m (if k > 0 then k - 1 else 0) s.messages
  | none => s.messages

def sendMap (s : Snapshot n) (m : Packet n) : Messages n :=
  match lookup s m with
  | some k => TMap.insert m (if k < 2 then k + 1 else 2) s.messages
  | none => TMap.insert m 1 s.messages

private theorem filtered {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p] :
    (xs.filterMap fun x => if h : p x then some (⟨x, h⟩ : Subtype p) else none).unattach =
      xs.filter (fun x => decide (p x)) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    by_cases v : p h <;> simp [v, ih]

theorem dropExtracted_eq (th : Config n) (s : Snapshot n) :
    dropExtracted th s =
      ((packets s).attach.filter fun m => decide ((lookup s m.val).getD 0 > 0)).flatMap
        fun m => bagSuccess th s (discardMap s m.val) := by
  conv => lhs; whnf
  conv => rhs; whnf
  congr 2
  exact filtered (packets s).attach (fun m => (lookup s m.val).getD 0 > 0)

theorem duplicateExtracted_eq (th : Config n) (s : Snapshot n) :
    duplicateExtracted th s =
      ((packets s).attach.filter fun m => decide ((lookup s m.val).getD 0 = 1)).flatMap
        fun m => bagSuccess th s (sendMap s m.val) := by
  conv => lhs; whnf
  conv => rhs; whnf
  congr 2
  exact filtered (packets s).attach (fun m => (lookup s m.val).getD 0 = 1)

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

def netDecode (th : Config n) (s : Snapshot n) (m : Packet n) (w : BitVec 64) :=
  if w = 0 then []
  else bagSuccess th s (TMap.insert m (w.toNat - 1) (s.messages : Messages n))

def netRows (th : Config n) (s : Snapshot n) (duplicate : BitVec 64) :=
  (packets s).flatMap fun m =>
    netDecode th s m (RaftTimeout.network duplicate (.ofNat 64 ((lookup s m).getD 0)))

def fitsCounts (s : Snapshot n) : Prop :=
  ∀ m ∈ packets s, (lookup s m).getD 0 < 2^64

theorem drop_correct (th : Config n) (s : Snapshot n) (h : fitsCounts s) :
    netRows th s 0 = dropExtracted th s := by
  rw [dropExtracted_eq, select (packets s) (fun m => decide ((lookup s m).getD 0 > 0))
    (fun m => bagSuccess th s (discardMap s m))]
  unfold netRows
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m hm
  specialize h m hm
  unfold discardMap
  cases h' : lookup s m with
  | none => rfl
  | some k =>
    rw [h'] at h
    change k < 2^64 at h
    cases k with
    | zero => rfl
    | succ k =>
      have nz : BitVec.ofNat 64 (k+1) ≠ 0 := by
        rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
        exact Nat.succ_ne_zero _
      simp only [RaftTimeout.network, show ¬ (0 : BitVec 64) = 1 from by decide,
        ite_false, Option.getD_some, netDecode, ite_eq_right nz, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h, decide_eq_true_eq, ite_eq_left (Nat.succ_pos k)]

theorem duplicate_correct (th : Config n) (s : Snapshot n) (h : fitsCounts s) :
    netRows th s 1 = duplicateExtracted th s := by
  rw [duplicateExtracted_eq, select (packets s) (fun m => decide ((lookup s m).getD 0 = 1))
    (fun m => bagSuccess th s (sendMap s m))]
  unfold netRows
  apply congrArg List.flatten
  apply List.map_congr_left
  intro m hm
  specialize h m hm
  unfold sendMap
  cases h' : lookup s m with
  | none => rfl
  | some k =>
    rw [h'] at h
    change k < 2^64 at h
    by_cases one : k = 1
    · subst k
      rfl
    · have ne : BitVec.ofNat 64 k ≠ 1 := by
        rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
        exact one
      simp only [RaftTimeout.network, ite_true, Option.getD_some, ite_eq_right ne,
        netDecode, decide_eq_true_eq, ite_eq_right one]

end RaftTimeout
