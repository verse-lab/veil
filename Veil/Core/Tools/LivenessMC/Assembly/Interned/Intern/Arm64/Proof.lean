module

public import InternTable
public import PassImage
import Kraken.AArch64.Sep
import Kraken.Tactics
import all Kraken.Separation

public section

namespace GenericLasso.Interned.Arm64

open GenericLace.Native Lasso.InternNat Kraken.AArch64 Kraken.AArch64.AAPCS64
open Kraken.AArch64.Stack Std.ExtHashMap PassImage

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The linked AAPCS64 function returns the exact discovery ID and
new table size. Both lookup directions represent Lasso's resulting table. -/
theorem linked_intern {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]
    (ids states : W) (key : σ → W) (domain : List σ) (capacity : Nat)
    (t : IdTable σ) (s : σ) (ht : t.Indexed) (nd : domain.Nodup) (hs : s ∈ domain)
    (covered : t.states.toList ⊆ domain) (space : domain.length ≤ capacity)
    (small : capacity < 2 ^ 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    letI := layout
    let out := t.intern s
    GenericLasso.Interned.Arm64.encoding code = some bytes ∧
    out.2.states.toList ⊆ domain ∧ out.2.states.size ≤ capacity ∧
    out.2.Indexed ∧ t.Extends out.2 ∧ out.2.states[out.1]? = some s ∧
    CallSpec code "lasso_intern" ra
      (fun a => AAPCS64.Call 0 (tableAt ids states key domain capacity t ⋆ R) ra a ∧
        ArgU64 a ids ∧ a.regs.X1.toBitVec = states ∧
        a.regs.X2.toBitVec = BitVec.ofNat 64 t.states.size ∧ a.regs.X3.toBitVec = key s)
      (fun a b => AAPCS64.Ret 0 (tableAt ids states key domain capacity out.2 ⋆ R) ra a b ∧
        RetU64 b (BitVec.ofNat 64 out.1) ∧ b.regs.X1.toBitVec = BitVec.ofNat 64 out.2.states.size)
      (by decide) := by
  letI := layout
  obtain ⟨covered', fits⟩ := table_fits ht covered hs space
  refine ⟨encoded, covered', fits, IdTable.intern_indexed t ht s, IdTable.intern_extends t s,
    IdTable.intern_decode t ht s, ?_⟩
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro a ⟨⟨-, hlr, hmem⟩, hi, hr, hn, hk⟩
  simp only [Owned.zero, emp_sep] at hmem
  obtain ⟨⟨_, src⟩, result⟩ := access ht nd hs fits small hmem
  sym only =>
  kstep 1
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hi, hk, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft]
    exact src
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i v
  have test : (v != 0) = true ↔ tag t s ≠ 0 := by
    simp (config := { zetaDelta := true }) [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  simp only [test]
  split
  · rename_i hit
    rw [ite_eq_left hit] at result
    obtain ⟨hid, hsize, post⟩ := result
    sym only => kstep 3; tactic =>
    refine .done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
    · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self]
      rw [hlr]
      exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
    · simp only [Owned.zero, emp_sep]
      exact post
    · simp (config := { zetaDelta := true }) [hid, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    · simp (config := { zetaDelta := true }) [hn, hsize]
  rename_i miss
  rw [ite_eq_right miss] at result
  obtain ⟨hid, hsize, ⟨_, slot⟩, ⟨_, marker⟩, post⟩ := result
  sym only =>
  kstep 1
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hr, hn, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft]
    exact slot
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hi, hk, hr, hn, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft]
    exact marker
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  refine .done _ ⟨?_, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · simp (config := { zetaDelta := true }) only [BitVec.extractLsb'_eq_self]
    rw [hlr]
    exact Int64.toBitVec_inj.mp (by simp [Int64.ofInt])
  · simp (config := { zetaDelta := true }) [Owned.zero, emp_sep, hi, hk, hr, hn,
      BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft]
    simp at post
    exact post
  · simp (config := { zetaDelta := true }) [hn, hid]
  · simp (config := { zetaDelta := true }) [hn, hsize]

end GenericLasso.Interned.Arm64
