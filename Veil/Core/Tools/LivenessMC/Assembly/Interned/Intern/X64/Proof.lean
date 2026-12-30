module

public import InternTable
public import PassImage
import Kraken.X64.Sep
import Kraken.Tactics
import all Kraken.Separation

public section

namespace GenericLasso.Interned.X64

open GenericLace.Native Lasso.InternNat Kraken.X64 Kraken.X64.SysV
open Kraken.X64.Stack Std.ExtHashMap PassImage

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The linked System V AMD64 function returns the exact discovery ID and
new table size. Both lookup directions represent Lasso's resulting table. -/
theorem linked_intern {σ : Type u} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]
    (ids states : W) (key : σ → W) (domain : List σ) (capacity : Nat)
    (t : IdTable σ) (s : σ) (ht : t.Indexed) (nd : domain.Nodup) (hs : s ∈ domain)
    (covered : t.states.toList ⊆ domain) (space : domain.length ≤ capacity)
    (small : capacity < 2 ^ 64)
    (R : Mem 64 → Prop) (ra : Int64) :
    letI := layout
    let out := t.intern s
    GenericLasso.Interned.X64.encoding code = some bytes ∧
    out.2.states.toList ⊆ domain ∧ out.2.states.size ≤ capacity ∧
    out.2.Indexed ∧ t.Extends out.2 ∧ out.2.states[out.1]? = some s ∧
    CallSpec code "lasso_intern" ra
      (fun a => SysV.Call 0 (tableAt ids states key domain capacity t ⋆ R) ra a ∧
        ArgU64 a ids ∧ a.regs.rsi.toBitVec = states ∧
        a.regs.rdx.toBitVec = BitVec.ofNat 64 t.states.size ∧ a.regs.rcx.toBitVec = key s)
      (fun a b => SysV.Ret 0 (tableAt ids states key domain capacity out.2 ⋆ R) ra a b ∧
        RetU64 b (BitVec.ofNat 64 out.1) ∧ b.regs.rdx.toBitVec = BitVec.ofNat 64 out.2.states.size)
      (by decide) := by
  letI := layout
  obtain ⟨covered', fits⟩ := table_fits ht covered hs space
  refine ⟨encoded, covered', fits, IdTable.intern_indexed t ht s, IdTable.intern_extends t s,
    IdTable.intern_decode t ht s, ?_⟩
  rw [CallSpec, Kraken.CallSpec.eq_of_findIdx? rfl]
  rintro a ⟨⟨-, hdf, hmem⟩, hi, hr, hn, hk⟩
  simp only [Owned.zero, emp_sep] at hmem
  rw [sep_comm_l] at hmem
  obtain ⟨⟨_, src⟩, result⟩ := access ht nd hs fits small hmem
  clear hmem ht nd hs fits small
  sym only =>
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hi, hk, BitVec.ofInt_mul]
    exact src
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i v _
  have test : (!(v == BitVec.zero 64)) = true ↔ tag t s ≠ 0 := by
    simp (config := { zetaDelta := true }) [BitVec.zero, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
  simp only [test]
  split
  · rename_i hit
    rw [ite_eq_left hit] at result
    obtain ⟨hid, hsize, post⟩ := result
    rw [sep_comm_l] at post
    sym only => kstep 2; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
    · simp only [Owned.zero, emp_sep]
      exact Owned.intro post (Int.toBytes_length _ _)
    · simp (config := { zetaDelta := true }) [hid, BitVec.ofInt_ofBytes_toBytes 64 8 rfl]
    · exact hn.trans hsize.symm
  rename_i miss
  have size_eq : BitVec.ofNat 64 ((1 + t.states.size) % 18446744073709551616) =
      BitVec.ofNat 64 t.states.size + 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.add_comm]
  rw [ite_eq_right miss] at result
  obtain ⟨hid, hsize, ⟨_, slot⟩, ⟨_, marker⟩, post⟩ := result
  rw [sep_comm_l] at post
  sym only =>
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hr, hn, BitVec.ofInt_mul]
    exact slot
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hi, hk, hr, hn, BitVec.ofInt_mul]
    exact marker
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem =>
    tactic =>
    simp (config := { zetaDelta := true }) [hi, hk, hr, hn, BitVec.ofInt_mul]
    rw [size_eq]
    exact post
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · simp (config := { zetaDelta := true }) [Owned.zero, emp_sep, hi, hk, hr, hn, BitVec.ofInt_mul]
    rw [size_eq]
    exact Owned.intro post (Int.toBytes_length _ _)
  · exact hn.trans hid.symm
  · simp (config := { zetaDelta := true }) [hn, hsize]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.add_comm]

end GenericLasso.Interned.X64
