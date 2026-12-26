module

public import Cut
public import Recorded
import all Kraken.Separation

/-! Read back a FOUND component in live-stack order. Walk the contiguous
edge slice with the row lengths, so no relation between the individual
row pointers and the global buffer is required. -/

@[expose] public section

namespace GenericLasso.Interned.Boundary.Witness
open GenericLace.Native Lasso Std.ExtHashMap Stack Scan Flush

variable {σ : Type u}

/-- The first and third words of each live slot give the vertex
identity and the number of outgoing edges, respectively. -/
def slots (m : Mem 64) (ptr : σ → W) : W → List σ → List (Array σ) → Prop
  | _, [], [] => True
  | p, q :: qs, row :: rs =>
      Cell p (ptr q) m ∧ Cell (p+16) (.ofNat 64 row.size) m ∧ slots m ptr (p+24) qs rs
  | _, _, _ => False

def targets (m : Mem 64) (ptr : σ → W) : W → List σ → Prop
  | _, [] => True
  | p, q :: qs => Cell p (ptr q) m ∧ targets m ptr (p+16) qs

private theorem read_slots (l : Layout σ) (qs : List σ) (ss : List (Array σ)) (os : List (Array Nat))
    (size : ss.length = qs.length) (opts : os.length = qs.length)
    {p : W} {R : Mem 64 → Prop} {m : Mem 64}
    (mem : (liveAt l p (qs.zip (ss.zip os)) ⋆ R) m) : slots m l.ptr p qs ss := by
  induction qs generalizing ss os p R with
  | nil => simp at size; subst ss; trivial
  | cons q qs ih =>
    cases ss with
    | nil => simp at size
    | cons s ss =>
      cases os with
      | nil => simp at opts
      | cons o os =>
        rw [List.zip_cons_cons, List.zip_cons_cons, liveAt, sep_assoc] at mem
        refine ⟨rowAt.read mem, ?_, ?_⟩
        · obtain ⟨a,b,hu,hd,⟨e,_,slot⟩,rest⟩ := mem
          have h : (liveSlot p (l.ptr q) e (.ofNat 64 s.size) ⋆
              (liveAt l (p+24) (qs.zip (ss.zip os)) ⋆ R)) m := ⟨a,b,hu,hd,slot,rest⟩
          rw [liveSlot, sep_assoc, sep_comm_l, sep_assoc, sep_comm_l, sep_comm_l] at h
          exact ⟨_,h⟩
        · rw [sep_comm_l] at mem
          exact ih ss os (Nat.succ.inj size) (Nat.succ.inj opts) mem

private theorem read_targets (ptr : σ → W) (xs : List (σ × Nat))
    {p : W} {R : Mem 64 → Prop} {m : Mem 64} (mem : (packed ptr p xs ⋆ R) m) :
    targets m ptr p (xs.map Prod.fst) := by
  induction xs generalizing p R with
  | nil => trivial
  | cons x xs ih =>
    rcases x with ⟨q,b⟩
    rw [packed, sep_assoc] at mem
    refine ⟨⟨_,mem⟩, ?_⟩
    rw [sep_comm_l, sep_assoc, sep_comm_l] at mem
    exact ih mem

private theorem pairs_eq (ss : Array σ) (os : Array Nat) (k : Nat) :
    (pairs ss os k).map Prod.fst = ss.toList.drop k := by
  induction k using pairs.induct (ss := ss) with
  | case1 i lt ih =>
    rw [pairs, dite_eq_left lt, List.map_cons, ih,
      List.drop_eq_getElem_cons (l := ss.toList) (i := i) (by simpa using lt)]
    rfl
  | case2 i ge => rw [pairs, dite_eq_right ge, List.drop_eq_nil_of_le (by simpa using ge)]; rfl

theorem buffer_eq (ss : Array (Array σ)) (os : Array (Array Nat)) (lo : Nat) :
    (buffer ss os lo).map Prod.fst = (ss.toList.drop lo).flatMap Array.toList := by
  induction lo using buffer.induct (ss := ss) with
  | case1 i lt ih =>
    rw [buffer, dite_eq_left lt, List.map_append, pairs_eq, ih,
      List.drop_eq_getElem_cons (l := ss.toList) (i := i) (by simpa using lt)]
    rfl
  | case2 i ge => rw [buffer, dite_eq_right ge, List.drop_eq_nil_of_le (by simpa using ge)]; rfl

variable [BEq σ] [Hashable σ] {L : Type w} {c : Component σ}

set_option maxHeartbeats 1500000 in
/-- The witness vertices, row lengths and ordered edge targets exposed
by the machine's FOUND result equal the reference component. -/
theorem read (cs : CompiledSpec σ L) (cr : Nat) (b : Cut c) (v : c.Valid cs.numMarks)
    (spec mask : W) {R F : Mem 64 → Prop} {m : Mem 64}
    (mem : (c.found (c.fields cs.numMarks (b.data cs cr spec mask R)) ⋆ F) m) :
    let lo := c.step.pos
    let ids := c.a.live.toList.drop lo
    let rs := c.retained.liveSuccs.toList.drop lo
    slots m c.l.ptr (endAt c.l.live lo 24) ids rs ∧
      targets m c.l.ptr c.saved.edges (rs.flatMap Array.toList) := by
  intro lo ids rs
  constructor
  · have hs : c.retained.liveSuccs.size = c.a.live.size := v.valid.succs
    have ho : c.retained.liveOpts.size = c.a.live.size := v.valid.opts
    apply read_slots c.l ids rs (c.retained.liveOpts.toList.drop lo)
      (by simp [ids,rs,hs]) (by simp [ids,ho])
    simp only [Component.found, liveAfter, sep_assoc] at mem
    rw [sep_comm_l] at mem
    simp only [rows, List.zip_eq_zipWith, List.drop_zipWith] at mem ⊢
    exact mem
  · unfold rs
    rw [← buffer_eq _ c.retained.liveOpts]
    rw [b.scan cs cr spec mask R v] at mem
    simp only [Component.found, Component.fields, Component.scanData, inputsAt, sep_assoc] at mem
    repeat rw [sep_comm_l _ (packed _ _ _)] at mem
    exact read_targets c.l.ptr c.slice mem

private theorem extract_end {α : Type u} (xs : Array α) (lo stop : Nat) (size : xs.size = stop) :
    (xs.extract lo stop).toList = xs.toList.drop lo := by
  subst stop
  simp [List.extract]
  exact List.take_of_length_le (by simp)

/-- Every part of the component needed by the later witness traversal.
Starting at the end of the array prefix, consume the counts in order to
split the target words into exactly the reference successor lists. -/
theorem found [Inhabited σ] (cs : CompiledSpec σ L) (cr : Nat)
    (b : Cut c) (v : c.Valid cs.numMarks) (spec mask : W)
    {R F : Mem 64 → Prop} {m : Mem 64}
    (mem : (c.found (c.fields cs.numMarks (b.data cs cr spec mask R)) ⋆ F) m) :
    let a := (Close.resume cr c.a c.step mask 0).1
    slots m c.l.ptr (endAt c.l.live c.step.pos 24) a.witness.toList a.witnessSuccs.toList ∧
      targets m c.l.ptr c.saved.edges (a.witnessSuccs.toList.flatMap Array.toList) ∧
      Cell (c.pass+160) mask m ∧ a.witnessOpts = Select.decode mask := by
  intro a
  obtain ⟨header, edges⟩ := read cs cr b v spec mask mem
  have ids : a.witness.toList = c.a.live.toList.drop c.step.pos := extract_end _ _ _ rfl
  have paths : a.witnessSuccs.toList = c.retained.liveSuccs.toList.drop c.step.pos :=
    extract_end c.retained.liveSuccs _ c.a.live.size v.valid.succs
  rw [ids,paths]
  refine ⟨header, edges, ?_, rfl⟩
  simp only [Component.found, Component.fields, Cut.data, Component.property, Select.inputAt,
    sep_assoc] at mem
  repeat rw [sep_comm_l _ (wordAt (c.pass+160) mask)] at mem
  exact ⟨_,mem⟩

/-- A component read from the returned memory, in terms of the logical
Lean result. The first live slot and first edge are loaded from the
closing frame. No per-vertex edge pointers need to be trusted. -/
structure Readback (c : Component σ) (a : StreettAuxF σ) (m : Mem 64) : Prop where
  start : Cell (c.frame+48) (endAt c.l.live c.step.pos 24) m
  stop : Cell (c.pass+48) (endAt c.l.live c.a.live.size 24) m
  edges : Cell (c.frame+32) c.saved.edges m
  rows : slots m c.l.ptr (endAt c.l.live c.step.pos 24) a.witness.toList a.witnessSuccs.toList
  lengths : ∀ r ∈ a.witnessSuccs.toList, r.size < 2^60
  successors : targets m c.l.ptr c.saved.edges (a.witnessSuccs.toList.flatMap Array.toList)
  options : ∃ mask, Cell (c.pass+160) mask m ∧ a.witnessOpts = Select.decode mask

private theorem unchanged (a : StreettAuxF σ) (rest : List (Lasso.InternNat.Frame σ Nat)) :
    let b := Recorded.materialize a rest
    b.witness = a.witness ∧ b.witnessSuccs = a.witnessSuccs ∧ b.witnessOpts = a.witnessOpts := by
  induction rest with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons _ _ ih => exact ih

omit [BEq σ] [Hashable σ] in
private theorem row_length (xs : List (Array σ)) (r : Array σ) (member : r ∈ xs) :
    r.size ≤ (xs.flatMap Array.toList).length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, Array.length_toList]
    rcases List.mem_cons.mp member with rfl | m
    · omega
    · have := ih m; omega

theorem readback [Inhabited σ] (cs : CompiledSpec σ L) (cr : Nat)
    (b : Cut c) (v : c.Valid cs.numMarks) (short : b.bits.length < 2^60)
    (spec mask : W) (logical : StreettAuxF σ) (rest : List (Lasso.InternNat.Frame σ Nat))
    (eq : (Close.resume cr c.a c.step mask 0).1 = Recorded.materialize logical rest)
    {R F : Mem 64 → Prop} {m : Mem 64}
    (mem : (c.found (c.fields cs.numMarks (b.data cs cr spec mask R)) ⋆ F) m) :
    Readback c logical m := by
  obtain ⟨rows, edges, value, opts⟩ := found cs cr b v spec mask mem
  obtain ⟨ids, succ, selected⟩ := unchanged logical rest
  rw [eq, ids, succ] at rows
  rw [eq, succ] at edges
  rw [eq, selected] at opts
  rw [Component.found, sep_assoc, sep_comm_l, sep_assoc] at mem
  obtain ⟨stop, start⟩ := limits.read mem
  refine ⟨start,stop,?_,rows,?_,edges,⟨mask,value,opts⟩⟩
  · rw [sep_comm_l, sep_assoc, cursorsAt, sep_assoc, sep_comm_l, sep_assoc, copyAt, sep_assoc,
        sep_comm_l] at mem
    exact ⟨_,mem⟩
  · intro r hr
    apply Nat.lt_of_le_of_lt (row_length _ _ hr)
    have paths : logical.witnessSuccs.toList = c.retained.liveSuccs.toList.drop c.step.pos := by
      rw [← succ, ← eq]
      exact extract_end c.retained.liveSuccs _ c.a.live.size v.valid.succs
    rw [paths, ← buffer_eq _ c.retained.liveOpts, List.length_map]
    change c.slice.length < 2^60
    rw [← (b.split v).2.2, List.length_drop]
    omega

end GenericLasso.Interned.Boundary.Witness
