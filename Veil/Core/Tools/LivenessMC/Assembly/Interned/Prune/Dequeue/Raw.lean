module

public import Supply
public import Tags
import all Lasso.InternNat.Check
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Loop.Input
open GenericLace.Native Lasso Lasso.InternNat Recheck

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} {μ : Type x}

/-- Keep exactly the target/mark zip used by filterExpand. The DFS reads
options by index and uses zero where the expansion omitted a word. -/
def pack : List σ → List (Std.HashSet Nat) → List Nat → List (Keep.Item σ)
  | [], _, _ | _, [], _ => []
  | q :: qs, m :: ms, os => ⟨q,m,os.head?.getD 0⟩ :: pack qs ms os.tail

def items (row : Row σ) : List (Keep.Item σ) :=
  pack row.1.toList row.2.1.toList row.2.2.toList

def optsPresent (row : Row σ) : Bool := !row.2.2.isEmpty

theorem pack_size (xs : List σ) (ms : List (Std.HashSet Nat)) (os : List Nat) :
    (pack xs ms os).length ≤ xs.length := by
  induction xs generalizing ms os with
  | nil => simp [pack]
  | cons x xs ih =>
    cases ms <;> simp [pack,ih]

theorem pack_mem (xs : List σ) (ms : List (Std.HashSet Nat)) (os : List Nat)
    (x : Keep.Item σ) (h : x ∈ pack xs ms os) : x.target ∈ xs := by
  induction xs generalizing ms os with
  | nil => simp [pack] at h
  | cons q qs ih =>
    cases ms with
    | nil => simp [pack] at h
    | cons m ms =>
      rw [pack,List.mem_cons] at h
      rcases h with rfl | inRest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ inRest)

theorem items_size (row : Row σ) : (items row).length ≤ row.1.size :=
  Nat.le_trans (pack_size row.1.toList row.2.1.toList row.2.2.toList) (by simp)

variable {d : Space σ} {cs : CompiledSpec σ L} {row : Row σ}
    {g : W} {tag : σ → W} {member : σ → Bool}

def ofRow (p : W) (ok : Legal d cs row) (tags : Tags d.keys g tag member) : Input σ where
  keys := d.keys
  unique := d.unique
  gen := g
  tag := tag
  member := member
  test := tags.test
  opts := optsPresent row
  ptr := p
  xs := items row
  covered := fun x hx => ok.closed _ (by simpa using pack_mem row.1.toList row.2.1.toList row.2.2.toList x hx)

theorem ofRow_size (p : W) (ok : Legal d cs row) (tags : Tags d.keys g tag member) :
    (ofRow p ok tags).xs.length ≤ d.degree := Nat.le_trans (items_size row) ok.size

private def pairs : List σ → List Nat → List (σ × Nat)
  | [], _ => []
  | q :: qs, os => (q,os.head?.getD 0) :: pairs qs os.tail

private theorem scan_pairs (xs : Array σ) (os : Array Nat) (k : Nat) :
    Scan.pairs xs os k = pairs (xs.toList.drop k) (os.toList.drop k) := by
  rw [Scan.pairs]
  split
  · rename_i h
    rw [scan_pairs xs os (k+1),List.drop_eq_getElem_cons (by simpa using h :
       k < xs.toList.length),pairs]
    simp
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt h : xs.toList.length ≤ k)]
    rfl
termination_by xs.size-k

private theorem packed_pairs (opts : Bool) (xs : List (Keep.Item σ)) :
    pairs (xs.map Keep.Item.target) (if opts then xs.map Keep.Item.bits else []) =
    xs.map (Keep.pair opts) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases opts <;> simp [pairs,Keep.pair] at ih ⊢ <;> exact ih

private def keep (p : σ → Bool) (xs : List σ) (ys : List α) :=
  (xs.zip ys).filter (fun x => p x.1)

private theorem projected (p : σ → Bool) (xs : List σ) (ms : List (Std.HashSet Nat))
    (os : List Nat) (opts : Bool) (enabled : os ≠ [] → opts = true) :
    let ys := Keep.select p (pack xs ms os)
    let zs := keep p xs ms
    ys.map Keep.Item.target = zs.map Prod.fst ∧
    ys.map Keep.Item.marks = zs.map Prod.snd ∧
    ys.map (Keep.pair opts) = pairs (zs.map Prod.fst) ((keep p xs os).map Prod.snd) := by
  induction xs generalizing ms os with
  | nil => simp [Keep.select,pack,keep,pairs]
  | cons x xs ih =>
    cases ms with
    | nil => simp [Keep.select,pack,keep,pairs]
    | cons m ms =>
      have induct := ih ms os.tail (by intro h; exact enabled (by rintro rfl; contradiction))
      cases os with
      | nil =>
        cases hx : p x <;>
          simp [Keep.select,pack,keep,pairs,hx,Keep.pair,List.zip_cons_cons] at induct ⊢ <;>
          exact induct
      | cons o os =>
        have yes := enabled (by simp)
        cases hx : p x <;>
          simp [Keep.select,pack,keep,pairs,hx,Keep.pair,List.zip_cons_cons,yes] at induct ⊢ <;>
          exact induct

/-- Arrays with short or trailing option payloads may differ as arrays,
yet they present exactly the same option on every inspected edge. -/
def SameRow (a b : Row σ) : Prop :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Scan.pairs a.1 a.2.2 0 = Scan.pairs b.1 b.2.2 0

theorem SameRow.response [BEq σ] [Hashable σ] {a b : Expansion σ} (h : SameRow a.val b.val)
    (c : Arena σ L) (q : σ) (f : W) (height n : Nat) :
    c.response q f height n a = c.response q f height n b := by
  unfold Arena.response Arena.writeRow
  rw [h.2.2,h.2.1,h.1]

private theorem selected_projection (p : σ → Bool) (r : Row σ) :
    SameRow (Keep.row (optsPresent r) (Keep.select p (items r))) (filterExpand r p) := by
  have yes : r.2.2.toList ≠ [] → optsPresent r = true := by
    simp [optsPresent,Array.isEmpty]
  obtain ⟨targets,marks,bits⟩ :=
    projected p r.1.toList r.2.1.toList r.2.2.toList (optsPresent r) yes
  have kept : (if r.2.2.isEmpty then #[] else
       ((r.1.zip r.2.2).filter fun z => p z.1).map Prod.snd).toList =
       (keep p r.1.toList r.2.2.toList).map Prod.snd := by
    split
    · rename_i h
      have empty : r.2.2.toList = [] := by simpa [Array.isEmpty] using h
      simp [keep,empty]
    · simp [keep]
  unfold SameRow filterExpand
  dsimp only
  constructor
  · simpa only [Keep.row,items,keep,←Array.toList_inj,Array.toList_map,Array.toList_filter,
      Array.toList_zip,List.toList_toArray] using targets
  constructor
  · simpa only [Keep.row,items,keep,←Array.toList_inj,Array.toList_map,Array.toList_filter,
      Array.toList_zip,List.toList_toArray] using marks
  · rw [scan_pairs,scan_pairs,kept]
    simp only [Keep.row,List.drop_zero,List.toList_toArray,apply_ite Array.toList,
      packed_pairs,items,Array.toList_map,Array.toList_filter,Array.toList_zip]
    exact bits

theorem ofRow_projected (p : W) (ok : Legal d cs row) (tags : Tags d.keys g tag member) :
    SameRow (ofRow p ok tags).output.val (filterExpand row member) := by
  simp only [output,ofRow,Keep.filter]
  exact selected_projection member row

private theorem whole (xs : List σ) (ms : List (Std.HashSet Nat)) (os : List Nat)
    (aligned : ms.length = xs.length) (opts : Bool) (enabled : os ≠ [] → opts = true) :
    let ys := pack xs ms os
    ys.map Keep.Item.target = xs ∧ ys.map Keep.Item.marks = ms ∧
      ys.map (Keep.pair opts) = pairs xs os ∧
      (os.length = xs.length → ys.map Keep.Item.bits = os) := by
  induction xs generalizing ms os with
  | nil => simp [pack,pairs] at aligned ⊢
           exact aligned
  | cons x xs ih =>
    cases ms with
    | nil => simp at aligned
    | cons m ms =>
      have induct := ih ms os.tail (Nat.succ.inj aligned)
        (by intro h; exact enabled (by rintro rfl; contradiction))
      cases os with
      | nil =>
        simp only [List.tail_nil] at induct
        simpa [pack,pairs,Keep.pair] using And.intro induct.1 (And.intro induct.2.1 induct.2.2.1)
      | cons o os =>
        have yes := enabled (by simp)
        simpa [pack,pairs,Keep.pair,yes] using induct

/-- An empty optional array stays empty. Full option arrays preserve
even their exact lengths and contents. -/
theorem ofRow_exact (p : W) (ok : Legal d cs row) (tags : Tags d.keys g tag member)
    (aligned : row.2.1.size = row.1.size)
    (opts : row.2.2.isEmpty ∨ row.2.2.size = row.1.size) :
    Keep.row (ofRow p ok tags).opts (ofRow p ok tags).xs = row := by
  have yes : row.2.2.toList ≠ [] → optsPresent row = true := by
    simp [optsPresent,Array.isEmpty]
  obtain ⟨targets,marks,_,bits⟩ :=
    whole row.1.toList row.2.1.toList row.2.2.toList (by simpa) (optsPresent row) yes
  apply Prod.ext
  · simpa only [Keep.row,ofRow,items,←Array.toList_inj,List.toList_toArray] using targets
  apply Prod.ext
  · simpa only [Keep.row,ofRow,items,←Array.toList_inj,List.toList_toArray] using marks
  · simp only [ofRow,Keep.row,optsPresent,items]
    by_cases h : row.2.2.isEmpty
    · have eq : row.2.2 = #[] := by simpa [Array.isEmpty] using h
      simp [eq]
    · have len := opts.resolve_left h
      simp only [Bool.eq_false_iff.mpr h]
      rw [←Array.toList_inj,List.toList_toArray]
      exact bits (by simpa)

theorem ofRow_restricted {σ : Type u} [BEq σ] [Hashable σ] [Inhabited σ]
    {d : Space σ} {tag : σ → W} (p : W)
    (cs : CompiledSpec σ L) (expand : Prune.ExpansionFn σ L μ)
    (b : Candidate σ) (m : μ) (q : σ)
    (ok : Legal d cs (expand m (b.region cs) q).1)
    (tags : Tags d.keys g tag b.states.contains)
    (c : Arena σ L) (f : W) (h n : Nat) :
    c.response q f h n (ofRow p ok tags).output =
      c.response q f h n (Recheck.restricted cs expand b m q).1 :=
  SameRow.response (ofRow_projected p ok tags) c q f h n

theorem ofRow_initial [BEq σ] [Hashable σ] (p : W) (e : Expansion σ)
    (ok : Legal d cs e.val) (c : Arena σ L) (q : σ) (f : W) (h n : Nat) :
    c.response q f h n (ofRow p ok (Tags.initial d.keys)).output = c.response q f h n e := by
  apply SameRow.response
  rw [Input.unrestricted _ (by intros; rfl)]
  have yes : e.val.2.2.toList ≠ [] → optsPresent e.val = true := by
    simp [optsPresent,Array.isEmpty]
  obtain ⟨targets,marks,bits,_⟩ :=
    whole e.val.1.toList e.val.2.1.toList e.val.2.2.toList (by simpa using e.property)
      (optsPresent e.val) yes
  unfold SameRow
  constructor
  · simpa only [Keep.row,ofRow,items,←Array.toList_inj,List.toList_toArray] using targets
  constructor
  · simpa only [Keep.row,ofRow,items,←Array.toList_inj,List.toList_toArray] using marks
  · rw [scan_pairs,scan_pairs]
    simp only [Keep.row,ofRow,List.drop_zero,List.toList_toArray,items]
    erw [apply_ite Array.toList,List.toList_toArray]
    exact (packed_pairs (optsPresent e.val) (items e.val)).trans bits

end GenericLasso.Interned.Loop.Input
