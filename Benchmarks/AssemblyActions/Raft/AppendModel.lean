module

public import Append
public import ClientModel

@[expose] public section

namespace RaftAppend
open Veil Raft RaftTimeout GenericLace.Native RaftPackets

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def encodeEntry (x : logEntry) : Entry := (.ofNat 64 x.term, .ofNat 64 x.value)

def decodeEntry (x : Entry) : logEntry := ⟨x.1.toNat, x.2.toNat⟩

abbrev logAt (s : Snapshot n) (i : Server n) : List logEntry := FinmapLike.get s.log i

def encodedLog (s : Snapshot n) (i : Server n) := (logAt s i).map encodeEntry

structure Fits (th : Config n) (s : Snapshot n) (i : Server n) : Prop where
  current : requests s < 2 ^ 63
  limit : th.MaxClientRequests < 2 ^ 63
  entries : ∀ e ∈ logAt s i, e.term < 2 ^ 64 ∧ e.value < 2 ^ 64

omit [NeZero n] in
theorem log_roundtrip (th : Config n) (s : Snapshot n) (i : Server n) (fits : Fits th s i) :
    (encodedLog s i).map decodeEntry = logAt s i := by
  rw [encodedLog, List.map_map]
  conv => rhs; rw [← List.map_id (logAt s i)]
  apply List.map_congr_left
  intro e mem
  have ⟨t,v⟩ := fits.entries e mem
  simp [decodeEntry, encodeEntry, Nat.mod_eq_of_lt t, Nat.mod_eq_of_lt v]

def decode (th : Config n) (s : Snapshot n) (i : Server n) (out : W × List Entry) :
    TsilT (PeDivM (List Choice)) (Except Int PUnit × Snapshot n) :=
  if out.1 = 0 then []
  else [([], DivM.res (.ok (), { s with
    allLogs := TSet.union s.allLogs (TSet.map th.Server (fun j => FinmapLike.get s.log j))
    log := FinmapLike.insert i (out.2.map decodeEntry) s.log
    clientRequests := out.1.toNat }))]

def result (th : Config n) (s : Snapshot n) (i : Server n) :=
  append (encodedLog s i) (encode (role s i)) (.ofNat 64 (term s i))
    (.ofNat 64 (requests s)) (.ofNat 64 th.MaxClientRequests)

theorem successors (th : Config n) (s : Snapshot n) (i : Server n)
    (bounds : inBounds th s) (fits : Fits th s i) :
    letI : LogSwitch := ⟨false⟩
    decode th s i (result th s i) =
      Raft.NextAct.extracted (Config n) (Snapshot n) (Server n) (Members n) serverStates_IndT
        (Messages n) (Voters n) (Elections n) Logs (.ClientRequest i) th s := by
  change _ = clientExtracted th s i
  rw [clientExtracted_eq]
  have r : encode (role s i) = 2 ↔ role s i = .Leader := by cases role s i <;> decide
  have c := fits.current
  have l := fits.limit
  have t := (bound_iff th s).mp bounds i
  have h₁ : requests s < 2 ^ 64 := by omega
  have h₂ : requests s + 1 < 2 ^ 64 := by omega
  have h₃ : th.MaxClientRequests < 2 ^ 64 := by omega
  have h₄ : term s i < 2 ^ 64 := by omega
  have lt : BitVec.ofNat 64 (requests s) < BitVec.ofNat 64 th.MaxClientRequests ↔
      requests s < th.MaxClientRequests := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₃]
  simp only [result, append, lt, r]
  split
  · rename_i h
    simp only [decode, ite_eq_right (increment (lt.mpr h.2)), List.map_append,
      log_roundtrip th s i fits, List.map_cons, List.map_nil, decodeEntry,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₄,
      show (1 : W).toNat = 1 by rfl, Nat.mod_eq_of_lt h₂]
    rfl
  · rfl

end RaftAppend
