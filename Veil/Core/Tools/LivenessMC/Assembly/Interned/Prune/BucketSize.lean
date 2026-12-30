module

public import Order
public import Scan
import all Init.Data.Nat.Power2.Basic

@[expose] public section

namespace GenericLasso.Interned.Capture
open GenericLace.Native

/-- The sizing loop compares 4*n to 3*w+3, avoiding a division on
each iteration. Its final power is Lean's bucket count. -/
inductive Growth (n : Nat) : Nat → Prop
  | done {w} (lt : n*4 < 3*w+3) (eq : w = width n) : Growth n w
  | more {w} (ge : ¬ n*4 < 3*w+3) (rest : Growth n (w+w)) : Growth n w

private theorem grow (n w : Nat) (power : w.isPowerOfTwo) (le : w ≤ width n) :
    Growth n w := by
  by_cases lt : n*4 < 3*w+3
  · have bound : width n ≤ w := Nat.nextPowerOfTwo_le (by omega) power
    exact .done lt (Nat.le_antisymm le bound)
  have past : w < width n := by
    have := Nat.le_nextPowerOfTwo (n*4/3)
    unfold width
    omega
  have next : w+w ≤ width n := by
    obtain ⟨i,hi⟩ := power
    obtain ⟨k,hk⟩ : (width n).isPowerOfTwo := Nat.isPowerOfTwo_nextPowerOfTwo _
    rw [hi,hk] at past ⊢
    have small : i+1 ≤ k := Nat.lt_of_not_ge (fun h => Nat.not_le_of_lt past (Nat.pow_le_pow_right (by decide) h))
    simpa [Nat.pow_succ,Nat.mul_two] using Nat.pow_le_pow_right (n:=2) (by decide) small
  exact .more lt (grow n (w+w) (by simpa [Nat.mul_two] using
    Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo power) next)
termination_by width n - w
decreasing_by have := Nat.pos_of_isPowerOfTwo power; omega

theorem growth (n : Nat) : Growth n 1 :=
  grow n 1 Nat.isPowerOfTwo_one (Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _))

theorem Growth.bound {n w : Nat} (h : Growth n w) : w ≤ width n := by
  induction h with
  | done _ eq => exact Nat.le_of_eq eq
  | more _ _ ih => omega

theorem fits (n : Nat) (hn : n < 2 ^ 58) : width n ≤ 2 ^ 59 :=
  Nat.nextPowerOfTwo_le (by omega) ⟨59, rfl⟩

theorem room (n : Nat) (positive : 0 < n) : width n ≤ 3*n := by
  have step (w : Nat) (h : Growth n w) (limit : w ≤ 3*n) : width n ≤ 3*n := by
    induction h with
    | done lt eq => omega
    | more le _ ih => exact ih (by omega)
  exact step 1 (growth n) (by omega)

theorem triple (w : Nat) :
    BitVec.ofNat 64 w + BitVec.ofNat 64 w + BitVec.ofNat 64 w + 3 = BitVec.ofNat 64 (3*w+3) := by
  rw [show 3*w+3 = w+w+w+3 by omega, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
  rfl

end GenericLasso.Interned.Capture
