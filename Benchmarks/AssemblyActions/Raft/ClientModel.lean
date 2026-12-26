module

public import TimeoutModel
public import ClientWord

@[expose] public section

namespace RaftTimeout
open Veil Raft

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def clientExtracted (th : Config n) (s : Snapshot n) (i : Server n) :=
  letI : LogSwitch := ⟨false⟩
  Raft.ClientRequest.ext.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
    (Messages n) (Voters n) (Elections n) Logs i th s

abbrev requests (s : Snapshot n) : Nat := s.clientRequests

def appendRequest (th : Config n) (s : Snapshot n) (i : Server n) (count : Nat) : Snapshot n :=
  let entry : logEntry := { term := term s i, value := requests s }
  let log : List logEntry := FinmapLike.get s.log i
  { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    log := FinmapLike.insert i (log ++ [entry]) s.log
    clientRequests := count }

theorem appendRequest_bound (th : Config n) (s : Snapshot n) (i : Server n) (count : Nat) :
    inBounds th (appendRequest th s i count) ↔ inBounds th s := by rfl

theorem clientExtracted_eq (th : Config n) (s : Snapshot n) (i : Server n) :
    clientExtracted th s i = if role s i = .Leader ∧ requests s < th.MaxClientRequests then
      [([], DivM.res (.ok (), appendRequest th s i (requests s + 1)))] else [] := by
  by_cases leader : role s i = .Leader
  · conv => lhs; whnf
    erw [ite_eq_left leader]
    conv => lhs; whnf
    by_cases room : requests s < th.MaxClientRequests
    · erw [ite_eq_left room, ite_eq_left (And.intro leader room)]
      rfl
    · erw [ite_eq_right room, ite_eq_right (mt And.right room)]
      rfl
  · conv => lhs; whnf
    erw [ite_eq_right leader, ite_eq_right (mt And.left leader)]
    rfl

def clientDecode (th : Config n) (s : Snapshot n) (i : Server n) (word : BitVec 64) :
    TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n) :=
  if word = 0 then []
  else [([], DivM.res (.ok (), appendRequest th s i word.toNat))]

def countWord (k : Nat) : BitVec 64 := .ofNat 64 (min k (2^64 - 1))

theorem countWord_eq (k : Nat) :
    (countWord k).toNat = min k (2^64 - 1) := by
  unfold countWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem client_correct (th : Config n) (s : Snapshot n) (i : Server n)
    (fits : th.MaxClientRequests < 2^64) :
    clientDecode th s i (client (encode (role s i)) (countWord (requests s))
      (.ofNat 64 th.MaxClientRequests)) = clientExtracted th s i := by
  have cmp : countWord (requests s) < BitVec.ofNat 64 th.MaxClientRequests ↔
      requests s < th.MaxClientRequests := by
    rw [BitVec.lt_def, countWord_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    omega
  have leader : encode (role s i) = 2 ↔ role s i = .Leader := by
    cases role s i <;> decide
  rw [clientExtracted_eq]
  unfold client
  split
  · rename_i h
    have room := cmp.mp h.2
    have inc : (countWord (requests s) + 1).toNat = requests s + 1 := by
      rw [BitVec.toNat_add, countWord_eq, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have nz : countWord (requests s) + 1 ≠ 0 := by
      intro eq
      rw [eq, show (0 : BitVec 64).toNat = 0 from rfl] at inc
      omega
    simp only [clientDecode, ite_eq_right nz, inc, ite_eq_left (And.intro (leader.mp h.1) room)]
  · rename_i h
    rw [ite_eq_right (fun g : role s i = .Leader ∧ requests s < th.MaxClientRequests =>
      h ⟨leader.mpr g.1, cmp.mpr g.2⟩)]
    rfl

end RaftTimeout
