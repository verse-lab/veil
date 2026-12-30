module

public import Driver
public import Lasso.InternNat.Table
import all Lasso.InternNat.Check
import all Lasso.InternNat.Table
import all Kraken.Separation

/-!
Physical representation of Lasso's system-state interner. The caller chooses
a dense word key for each system state. Each key owns a word in the forward
table, storing zero for an unseen state and one plus the discovery ID otherwise.
The reverse array holds keys in discovery order for decoding witnesses.
-/

@[expose] public section

namespace GenericLasso.Interned

open GenericLace.Native Lasso.InternNat Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ]

def tag (t : IdTable σ) (s : σ) : W :=
  match t.ids[s]? with
  | none => 0
  | some i => BitVec.ofNat 64 i + 1

def indexAt (base : W) (key : σ → W) (t : IdTable σ) : List σ → Mem 64 → Prop
  | [] => emp
  | s :: ss => wordAt (base + key s * 8) (tag t s) ⋆ indexAt base key t ss

def tableAt (ids states : W) (key : σ → W) (domain : List σ) (capacity : Nat)
    (t : IdTable σ) : Mem 64 → Prop :=
  indexAt ids key t domain ⋆
    wordsAt states (t.states.toList.map key ++ List.replicate (capacity - t.states.size) 0)

variable [LawfulBEq σ] [LawfulHashable σ]
  {ids states : W} {key : σ → W} {domain : List σ} {capacity : Nat}
  {t : IdTable σ} {s : σ} {R : Mem 64 → Prop} {m : Mem 64}

private theorem tag_other {x : σ} (hne : s ≠ x) :
    tag (t.intern s).2 x = tag t x := by
  rcases t with ⟨ids, states⟩
  simp only [tag, IdTable.intern, Std.HashMap.getThenInsertIfNew?_fst,
    Std.HashMap.getThenInsertIfNew?_snd]
  cases ids[s]? <;> simp [Std.HashMap.getElem?_insertIfNew, hne]

private theorem index_other (h : s ∉ domain) :
    indexAt ids key (t.intern s).2 domain = indexAt ids key t domain := by
  induction domain with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [indexAt, indexAt, ih h.2, tag_other h.1]

private theorem focus (nd : domain.Nodup) (hs : s ∈ domain) (t : IdTable σ) (ids : W)
    (key : σ → W) :
    ∃ F, indexAt ids key t domain = wordAt (ids + key s * 8) (tag t s) ⋆ F ∧
      indexAt ids key (t.intern s).2 domain =
        wordAt (ids + key s * 8) (tag (t.intern s).2 s) ⋆ F := by
  induction domain with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨notmem, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨indexAt ids key t xs, rfl, by rw [indexAt, index_other notmem]⟩
    · obtain ⟨F, eq, up⟩ := ih nd hs
      have ne : s ≠ x := fun he => notmem (he ▸ hs)
      refine ⟨wordAt (ids + key x * 8) (tag t x) ⋆ F, ?_, ?_⟩
      · rw [indexAt, eq, sep_comm_l]
      · rw [indexAt, up, tag_other ne, sep_comm_l]

private theorem split_words (base : W) (p q : List W) :
    wordsAt base (p ++ q) = wordsAt base p ⋆ wordsAt (tailAddr base p) q := by
  induction p generalizing base with
  | nil => simp [wordsAt, tailAddr, emp_sep]
  | cons x xs ih =>
    rw [List.cons_append, wordsAt, wordsAt, ih, tail_cons, sep_assoc]

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem intern_result :
    ((t.intern s).1, (t.intern s).2.states) =
      match t.ids[s]? with
      | some i => (i, t.states)
      | none => (t.states.size, t.states.push s) := by
  rcases t with ⟨ids, states⟩
  simp only [IdTable.intern, Std.HashMap.getThenInsertIfNew?_fst,
    Std.HashMap.getThenInsertIfNew?_snd]
  cases ids[s]? <;> rfl

/-- All access permissions, return values and writes for one call. The capacity
bound is needed only on a miss, so a full table can still be queried. -/
theorem access (ht : t.Indexed) (nd : domain.Nodup) (hs : s ∈ domain)
    (fits : (t.intern s).2.states.size ≤ capacity) (small : capacity < 2 ^ 64)
    (h : (tableAt ids states key domain capacity t ⋆ R) m) :
    let n := BitVec.ofNat 64 t.states.size
    let p := ids + key s * 8
    let q := states + n * 8
    let out := t.intern s
    let post := tableAt ids states key domain capacity out.2 ⋆ R
    Cell p (tag t s) m ∧
      if tag t s ≠ 0 then
        BitVec.ofNat 64 out.1 = tag t s - 1 ∧ BitVec.ofNat 64 out.2.states.size = n ∧ post m
      else
        BitVec.ofNat 64 out.1 = n ∧ BitVec.ofNat 64 out.2.states.size = n + 1 ∧
        Cell q 0 m ∧ Cell p 0 (write m q (key s)) ∧
        post (write (write m q (key s)) p (n + 1)) := by
  dsimp only
  obtain ⟨F, before, after⟩ := focus nd hs t ids key
  have newTag : tag (t.intern s).2 s = BitVec.ofNat 64 (t.intern s).1 + 1 := by
    simp [tag, IdTable.intern_ids t ht s]
  rw [tableAt, before, sep_assoc, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [tableAt, after, newTag, sep_assoc, sep_assoc]
  have result := intern_result (t := t) (s := s)
  cases lookup : t.ids[s]? with
  | some i =>
    have lt := ht.lt lookup
    simp only [lookup, Prod.mk.injEq] at result
    obtain ⟨hid, hstate⟩ := result
    rw [hstate] at fits
    have old : tag t s = BitVec.ofNat 64 i + 1 := by simp [tag, lookup]
    have nz : tag t s ≠ 0 := by
      rw [old]
      change BitVec.ofNat 64 i + BitVec.ofNat 64 1 ≠ 0
      rw [← BitVec.ofNat_add]
      intro eq
      have e := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      simp at e
    rw [ite_eq_left nz, hid, hstate, ← old, old, BitVec.add_sub_cancel]
    rw [old] at h
    exact ⟨rfl, rfl, h⟩
  | none =>
    simp only [lookup, Prod.mk.injEq] at result
    obtain ⟨hid, hstate⟩ := result
    rw [hstate, Array.size_push] at fits
    have old : tag t s = 0 := by simp [tag, lookup]
    rw [ite_eq_right (by simp [old]), hid, hstate, Array.size_push, BitVec.ofNat_add]
    refine ⟨rfl, rfl, ?_⟩
    have cap : capacity - t.states.size = (capacity - (t.states.size + 1)) + 1 := by omega
    have addr : tailAddr states (t.states.toList.map key) =
        states + BitVec.ofNat 64 t.states.size * 8 := by
      simp [tailAddr, BitVec.ofNat_mul, BitVec.mul_comm]
    rw [old, cap, List.replicate_succ, split_words, addr, wordsAt] at h
    rw [Array.toList_push, List.map_append, List.append_assoc, List.map_singleton,
      List.singleton_append, split_words, addr, wordsAt]
    simp only [sep_assoc] at h ⊢
    rw [sep_comm_l _ (wordAt _ 0), sep_comm_l _ (wordAt _ 0), sep_comm_l _ (wordAt _ 0)] at h
    refine ⟨⟨_, h⟩, ?_⟩
    have h₁ := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ (key s).toInt
    rw [sep_comm_l] at h₁
    refine ⟨⟨_, h₁⟩, ?_⟩
    rw [sep_comm_l _ (wordAt _ (key s)), sep_comm_l _ (wordAt _ (key s))]
    exact Mem.storeInt_sep _ 8 _ _ _ ⟨h₁, Int.toBytes_length _ _⟩ _

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem empty_index (k : Nat)
    (hkey : domain.map key = (List.range' k domain.length).map (BitVec.ofNat 64)) :
    indexAt ids key IdTable.empty domain =
      wordsAt (ids + BitVec.ofNat 64 k * 8) (List.replicate domain.length 0) := by
  induction domain generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hkey
    rw [indexAt, List.length_cons, List.replicate_succ, wordsAt, ih (k+1) hkey.2]
    simp [tag, IdTable.empty, hkey.1, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc]

omit [LawfulBEq σ] [LawfulHashable σ] in
/-- Two ordinary zero-initialized arrays satisfy the entry invariant when
the domain is enumerated in key order. -/
theorem tableAt_empty (ids states : W) (capacity : Nat)
    (hkey : domain.map key = (List.range domain.length).map (BitVec.ofNat 64)) :
    tableAt ids states key domain capacity IdTable.empty =
      wordsAt ids (List.replicate domain.length 0) ⋆ wordsAt states (List.replicate capacity 0) := by
  rw [List.range_eq_range'] at hkey
  rw [tableAt, empty_index 0 hkey]
  simp [IdTable.empty]

/-- Providing space for the whole key domain is sufficient for every
call. The order and multiplicity of queries are unrestricted. -/
theorem table_fits (ht : t.Indexed) (covered : t.states.toList ⊆ domain)
    (hs : s ∈ domain) (space : domain.length ≤ capacity) :
    (t.intern s).2.states.toList ⊆ domain ∧ (t.intern s).2.states.size ≤ capacity := by
  have subset : (t.intern s).2.states.toList ⊆ domain := by
    rcases t with ⟨ids, states⟩
    simp only [IdTable.intern, Std.HashMap.getThenInsertIfNew?_fst,
      Std.HashMap.getThenInsertIfNew?_snd]
    cases ids[s]?
    · simp [Array.toList_push, List.append_subset, hs, show states.toList ⊆ domain from covered]
    · exact covered
  have nodup : (t.intern s).2.states.toList.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj he
    have idx := IdTable.intern_indexed t ht s
    have a := List.getElem?_eq_getElem hi
    have b := List.getElem?_eq_getElem hj
    rw [he] at a
    simp only [Array.getElem?_toList] at a b
    exact Option.some.inj (((idx _ i).mpr a).symm.trans ((idx _ j).mpr b))
  exact ⟨subset, by simpa using Nat.le_trans (nodup.length_le_of_subset subset) space⟩

end GenericLasso.Interned
