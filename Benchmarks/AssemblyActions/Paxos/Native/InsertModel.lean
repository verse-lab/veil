module

public import Insert
public import MapsModel
import all Examples.TLA.Paxos

@[expose] public section

namespace PaxosNative
set_option maxHeartbeats 1500000
open Veil Paxos PaxosResponder GenericLace.Native Insertion

variable {A V Q : Type} {n : Nat} {C : Type} [Ord A] [Ord V]
local notation "M" => PaxosMsg A V n

structure Ordered (k : Codec A V) : Prop where
  acc : ∀ a b, compare (k.acc a).toNat (k.acc b).toNat = compare a b
  value : ∀ a b, compare (k.val a).toNat (k.val b).toNat = compare a b
  acc_fits : ∀ a, (k.acc a).toNat < 2 ^ 63
  val_fits : ∀ a, (k.val a).toNat < 2 ^ 63

/-- Zero denotes None. Positive value keys preserve the order of Some. -/
def finCodec (a v : Nat) [NeZero a] [NeZero v]
    (ha : a ≤ 2 ^ 63) (hv : v < 2 ^ 63) : Codec (Fin a) (Fin v) where
  acc i := .ofNat 64 i.val
  val o := .ofNat 64 (o.elim 0 (fun i => i.val+1))
  unpackAcc w := Fin.ofNat a w.toNat
  unpackVal w := if w = 0 then none else some (Fin.ofNat v (w.toNat-1))
  acc_inv i := by
    apply Fin.ext
    simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt (show i.val < 2^64 by omega)]
  val_inv o := by
    cases o with
    | none => rfl
    | some i =>
      have short : i.val + 1 < 2^64 := by omega
      have nz : BitVec.ofNat 64 (i.val+1) ≠ 0 := by
        simp [← BitVec.toNat_inj,Nat.mod_eq_of_lt short]
      change (if BitVec.ofNat 64 (i.val+1) = 0 then none else
        some (Fin.ofNat v ((BitVec.ofNat 64 (i.val+1)).toNat-1))) = some i
      rw [if_neg nz, Option.some.injEq]
      apply Fin.ext
      simp [Fin.ofNat,Nat.mod_eq_of_lt short,Nat.mod_eq_of_lt i.isLt]

theorem finCodec_ordered (a v : Nat) [NeZero a] [NeZero v]
    (ha : a ≤ 2 ^ 63) (hv : v < 2 ^ 63) : Ordered (finCodec a v ha hv) := by
  have acc (i : Fin a) : ((finCodec a v ha hv).acc i).toNat = i.val := by
    simp [finCodec,Nat.mod_eq_of_lt (show i.val < 2^64 by omega)]
  have val (i : Fin v) : ((finCodec a v ha hv).val (some i)).toNat = i.val + 1 := by
    simp [finCodec,Option.elim,Nat.mod_eq_of_lt (show i.val + 1 < 2^64 by omega)]
  have empty : ((finCodec a v ha hv).val none).toNat = 0 := rfl
  constructor
  · intro i j
    rw [acc,acc,Fin.compare_val]
  · intro i j
    cases i <;> cases j <;> simp only [val,empty]
    · rfl
    · simp [Nat.compare_eq_ite_lt]; rfl
    · simp [Nat.compare_eq_ite_lt]; rfl
    · simp [Nat.compare_eq_ite_lt,show ∀ x y : Fin v, compare (some x) (some y) =
        compare x.val y.val from fun _ _ => rfl]
  · intro i; rw [acc]; omega
  · intro o; cases o <;> simp only [empty,val] <;> omega

private theorem cmp_word (a b : W) (rest : Ordering) :
    thenCmp a b rest = (compare a.toNat b.toNat).then rest := by
  simp only [thenCmp, ← BitVec.toNat_inj, BitVec.lt_def, Nat.compare_eq_ite_lt]
  (repeat' split) <;> first | rfl | omega

theorem encode_order (k : Codec A V) (ord : Ordered k) (bound : n + 2 ≤ 2 ^ 63)
    (m m' : M) : order (encode k m) (encode k m') = compare m m' := by
  have self : ∀ (w : W) rest, thenCmp w w rest = rest := by simp [thenCmp]
  cases m <;> cases m' <;>
    simp only [order,encode,rank,self,cmp_word,ord.acc,ord.value,ballot_nat bound,
      Fin.compare_val] <;> rfl

theorem encode_fits (k : Codec A V) (ord : Ordered k) (bound : n + 2 ≤ 2 ^ 63)
    (m : M) : fits (encode k m) := by
  cases m <;> simp only [fits,rank,encode]
  all_goals repeat' apply And.intro
  all_goals first | exact ballot_fits bound _ | exact ord.acc_fits _ | exact ord.val_fits _ | decide

theorem encode_insert (k : Codec A V) (ord : Ordered k) (bound : n + 2 ≤ 2 ^ 63)
    (m : M) (xs : List M) :
    Insertion.insert (encode k m) (xs.map (encode k)) =
      (OrdList.sortedInsertNoDup m xs).map (encode k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Insertion.insert,OrdList.sortedInsertNoDup,encode_order k ord bound,ih]
    cases compare m x <;> rfl

variable [DecidableEq A] [Inhabited A] [DecidableEq V] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq C] [Inhabited C] [TSet A C] [Enumeration A]
  [Std.TransOrd A] [Std.LawfulEqOrd A] [Std.TransOrd V] [Std.LawfulEqOrd V]

local notation "S" => Paxos.State (FieldConcreteType A V Q n (OrdList M) C)

theorem step_messages (k : Codec A V) (s : S) (m : M)
    (ord : Ordered k) (bound : n + 2 ≤ 2 ^ 63) :
    Insertion.insert (encode k m) (messages k s) = messages k (successor k s (encode k m)) := by
  rw [messages, encode_insert k ord bound]
  have sent : (successor k s (encode k m)).msgs = TSet.insert m s.msgs := by
    cases m <;> simp [encode,successor,unpack_ballot bound,k.acc_inv,k.val_inv,
      PaxosPrepare.send,PaxosPropose.send,vote]
  rw [messages,sent]
  rfl

end PaxosNative
