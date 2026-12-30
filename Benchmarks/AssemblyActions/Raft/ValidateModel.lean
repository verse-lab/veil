module

public import Validate
public import InvariantModel

@[expose] public section

namespace RaftValidate
open Veil Raft RaftTimeout GenericLace.Native

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {n : Nat} [NeZero n]

def row (s : Snapshot n) (i : Server n) : Row := ⟨encode (role s i), .ofNat 64 (term s i)⟩
def rows (s : Snapshot n) : List Row := (List.finRange n).map (row s)
def result (s : Snapshot n) : W := scan (fun _ => false) (decrease s) (rows s)

private theorem enc_leader (r : serverStates_IndT) :
    encode r = 2 ↔ r = .Leader := by cases r <;> decide

private theorem eq_word (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem valid_word (a : Nat) (ha : a < 2^64) :
    valid (.ofNat 64 a) ↔ a < 3 := by
  change BitVec.ofNat 64 a = .ofNat 64 0 ∨ BitVec.ofNat 64 a = .ofNat 64 1 ∨
    BitVec.ofNat 64 a = .ofNat 64 2 ↔ _
  rw [eq_word _ _ ha (by decide), eq_word _ _ ha (by decide), eq_word _ _ ha (by decide)]
  omega

theorem terms (th : Config n) (s : Snapshot n) (fits : ∀ i, term s i < 2^64) :
    (∀ x ∈ rows s, valid x.term) ↔ inBounds th s := by
  rw [bound_iff]
  simp [rows, row, valid_word _ (fits _)]

theorem leaders (th : Config n) (s : Snapshot n) (fits : ∀ i, term s i < 2^64) :
    (rows s).Pairwise compatible ↔ oneLeader th s := by
  rw [rows, List.pairwise_map, List.pairwise_iff_getElem]
  simp only [List.length_finRange, List.getElem_finRange, compatible, row,
    enc_leader, ne_eq, eq_word _ _ (fits _) (fits _)]
  constructor
  · rintro pass ⟨i, j, neq, eq, left, right⟩
    change i ≠ j at neq
    rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun e => neq (Fin.ext e)) with lt | gt
    · exact pass i.val j.val i.isLt j.isLt lt left right eq
    · exact pass j.val i.val j.isLt i.isLt gt right left (Eq.symm eq)
  · intro pass i j hi hj lt left right eq
    exact pass ⟨⟨i,hi⟩, ⟨j,hj⟩, by simp [Nat.ne_of_lt lt], eq, left, right⟩

theorem checks (th : Config n) (s : Snapshot n) (fits : ∀ i, term s i < 2^64) :
    (result s ≠ 2 ↔ inBounds th s) ∧
    (result s = 0 ↔ inBounds th s ∧ oneLeader th s ∧ noDecrease th s) := by
  have nd : noDecrease th s ↔ decrease s = false := by
    change (decrease s ≠ true) ↔ _
    simp
  simp only [result, excluded, accepted, terms th s fits, leaders th s fits, nd]
  grind

end RaftValidate
