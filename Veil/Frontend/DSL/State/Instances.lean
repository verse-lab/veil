module

public import Std
public import Veil.Frontend.DSL.State.Concrete
public import Veil.Frontend.DSL.State.Data
public import Veil.Util.List
public import Veil.Util.ValueDisplay
public import Std.Data.ExtTreeMap.Lemmas

@[expose] public section
namespace Veil
open Lean

/-!
`BEq` instances

We need `BEq` instance, as we sometimes hope to store them in `HashSet` or `HashMap`,
e.g., debugging, when we hope to store the complete information of a state `σᵣ`.
-/
-- Keep executable comparisons on Lean's standard equality rather than Auto's meta-only instance.
-- This also remains compatible with Int.instLawfulBEq.
instance (priority := high) instBEqInt : BEq Int := instBEqOfDecidableEq

-- Unlike Std's instances, these compare stored keys using `BEq` rather than `Ord`.
scoped instance [Ord α] [BEq α]: BEq (Std.TreeSet α) where
  beq s1 s2 := s1.toArray == s2.toArray

scoped instance [Ord α] [BEq α] [BEq β]: BEq (Std.TreeMap α β) where
  beq s1 s2 := s1.toArray == s2.toArray

-- FIXME: provide more reasonable `BEq` instances; same below
instance : BEq (CanonicalFieldWrapper FieldDomain FieldCodomain) where
  beq _ _ := true

/-!
`Hashable` instances

We always need `Hashable` instance. When we run the model checker,
we always store the hashable value of state representation `σᵣ` in `HashSet`.
-/
scoped instance instHashableOfTreeSet [Hashable α] [Ord α]: Hashable (Std.TreeSet α) where
  hash s := s.foldl (fun r a => mixHash r (hash a)) 7

scoped instance instHashableOfTreeMap [Ord α] [Hashable α] [Hashable β] : Hashable (Std.TreeMap α β) where
  hash s := s.foldl (fun r a b => mixHash r (mixHash (hash a) (hash b))) 7

scoped instance instHashableOfExtTreeSet [Ord α] [Hashable α] [Std.TransOrd α]: Hashable (Std.ExtTreeSet α) where
  hash s := s.foldl (fun r a => mixHash r (hash a)) 7

scoped instance instHashableOfExtTreeMap [Ord α] [Hashable α] [Hashable β] [Std.TransOrd α]
  : Hashable (Std.ExtTreeMap α β) where
  hash s := s.foldl (fun r a b => mixHash r (mixHash (hash a) (hash b))) 7

instance : Hashable (CanonicalFieldWrapper FieldDomain FieldCodomain) where
  hash _ := 13

scoped instance instHashableForFiniteFunction {α : Type u} {β : Type v}
  [Veil.Enumeration α] [Hashable β] : Hashable (α → β) where
  hash f :=
    let l := Veil.Enumeration.allValues (α := α)
    l.foldl (fun r a => mixHash r (hash (f a))) 7

scoped instance [Hashable α] [Hashable β] : Hashable (Sum α β) where
  hash
    | .inl a => mixHash 0 (hash a)
    | .inr b => mixHash 1 (hash b)

/-!
`Ord` instances

If we want to use `symmetric reduction` in model checking, we need `Ord` instances
to make the states comparable.
 -/

attribute [scoped instance] lexOrd

scoped instance [Ord α] : Ord (Std.TreeSet α) where
  compare s1 s2 := compare s1.toArray s2.toArray

scoped instance [Ord α] [Ord β] : Ord (Std.TreeMap α β) where
  compare s1 s2 := compare s1.toArray s2.toArray

scoped instance [Ord α] [Std.TransOrd α] : Ord (Std.ExtTreeSet α) where
  compare s1 s2 := compare s1.toList s2.toList

scoped instance instOrdExtTreeMap [Ord α] [Ord β] [Std.TransOrd α]
: Ord (Std.ExtTreeMap α β) where
  compare m1 m2 := compare m1.toList m2.toList

/-!
`DecidableEq` instances
-/

scoped instance instDecidableMemList [DecidableEq α] (a : α) (l : List α) : Decidable (List.Mem a l) := List.instDecidableMemOfLawfulBEq a l

scoped instance instDecidableEqExtTreeSet [Ord α] [DecidableEq α] [Std.TransOrd α]
  : DecidableEq (Std.ExtTreeSet α) := fun t₁ t₂ =>
  decidable_of_iff (t₁.toList = t₂.toList) Std.ExtTreeSet.toList_inj

scoped instance instDecidableEqExtTreeMap [Ord α] [DecidableEq α] [DecidableEq β]
  [Std.TransOrd α] : DecidableEq (Std.ExtTreeMap α β) := fun m1 m2 =>
  decidable_of_iff (m1.toList = m2.toList) Std.ExtTreeMap.toList_inj

/-!
`Std.TransOrd` and `Std.LawfulEqOrd` instances
-/

scoped instance instTransOrdExtTreeSet [Ord α] [Std.TransOrd α]
  : Std.TransOrd (Std.ExtTreeSet α) where
  eq_swap := by
    intro s1 s2
    dsimp [compare]
    exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intro s1 s2 s3 h1 h2
    dsimp [compare] at *
    apply Std.TransCmp.isLE_trans h1 h2

scoped instance instTransOrdExtTreeMap [Ord α] [Ord β] [Std.TransOrd α] [Std.TransOrd β]
  : Std.TransOrd (Std.ExtTreeMap α β) where
  eq_swap := by
    intro m1 m2
    show compare m1 m2 = (compare m2 m1).swap
    show compare m1.toList m2.toList = (compare m2.toList m1.toList).swap
    exact Std.OrientedCmp.eq_swap
  isLE_trans := by
    intro m1 m2 m3 h1 h2
    -- Similarly for transitivity
    show (compare m1 m3).isLE = true
    show (compare m1.toList m3.toList).isLE = true
    have h1' : (compare m1.toList m2.toList).isLE = true := h1
    have h2' : (compare m2.toList m3.toList).isLE = true := h2
    exact Std.TransCmp.isLE_trans h1' h2'


scoped instance instLawfulOrdExtTreeSet [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
  : Std.LawfulEqOrd (Std.ExtTreeSet α) where
  compare_self := by
    intro s
    dsimp [compare]
    exact Std.ReflCmp.compare_self
  eq_of_compare := by
    intro s1 s2 h
    dsimp [compare] at h
    apply Std.ExtTreeSet.ext_mem
    intro a
    have : s1.toList = s2.toList := Std.LawfulEqCmp.eq_of_compare h
    rw [← Std.ExtTreeSet.mem_toList, this, Std.ExtTreeSet.mem_toList]


instance instLawfulOrdExtTreeMap
  [Ord α] [Ord β]
  [Std.TransOrd α]
  [Std.LawfulEqOrd α]
  [Std.LawfulEqOrd β]
  : Std.LawfulEqOrd (Std.ExtTreeMap α β) where
  compare_self := by
    intro m
    show compare m m = .eq
    show compare m.toList m.toList = .eq
    exact Std.ReflCmp.compare_self
  eq_of_compare := by
    intro m1 m2 h
    have h' : compare m1.toList m2.toList = .eq := h
    have : m1.toList = m2.toList := @Std.LawfulEqCmp.eq_of_compare _ compare _ _ _ h'
    exact Std.ExtTreeMap.toList_inj.mp this

/-!
  `Enumeration` instances

  If we want to execute transitions, we need to be able to enumerate
  (post-)states.

  `complete` can only be proved for `ExtTreeSet` and `ExtTreeMap` if
  the comparison between elements is done with `=`.
-/

private theorem insert_extTreeSet_ofList [Ord α] [DecidableEq α]
    [Std.TransOrd α] [Std.LawfulEqOrd α] (a : α) (l : List α) :
    (Std.ExtTreeSet.ofList l).insert a = Std.ExtTreeSet.ofList (a :: l) := by
  apply Std.ExtTreeSet.ext_mem
  intro k
  simp [Std.ExtTreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, eq_comm (a := k)]

private theorem extTreeSet_foldr_eq [Ord α] [DecidableEq α]
    [Std.TransOrd α] [Std.LawfulEqOrd α] (l : List α) :
    l.foldr
      (fun a sets => List.flatMap (fun s => [s, Std.ExtTreeSet.insert s a]) sets)
      [(∅ : Std.ExtTreeSet α)] =
      l.sublists.map (Std.ExtTreeSet.ofList ·) := by
  induction l with
  | nil => simp [List.sublists]
  | cons a l ih =>
    simp only [List.sublists, List.foldr_cons] at ih ⊢
    rw [ih, List.flatMap_map, List.map_flatMap]
    simp [insert_extTreeSet_ofList]

instance instEnumerationForExtTreeSet [Ord α] [Veil.Enumeration α] [DecidableEq α]
  [Std.TransOrd α] [Std.LawfulEqOrd α]
  : Veil.Enumeration (Std.ExtTreeSet α) where
  allValues := (Veil.Enumeration.allValues (α := α)).foldr
    (fun a sets => List.flatMap (fun s => [s, Std.ExtTreeSet.insert s a]) sets) [∅]
  complete := by
    intro s
    rw [extTreeSet_foldr_eq, List.mem_map]
    let l := Veil.Enumeration.allValues.filter (· ∈ s)
    exists l
    constructor
    · rw [Veil.List.mem_sublists]
      exact List.filter_sublist
    · apply Std.ExtTreeSet.ext_mem
      intro k
      rw [Std.ExtTreeSet.mem_ofList]
      grind

private theorem insertIfNew_extTreeMap_ofList [Ord α] [DecidableEq α]
    [Std.TransOrd α] [Std.LawfulEqOrd α] (a : α) (v : β) (l : List (α × β)) :
    (Std.ExtTreeMap.ofList l).insertIfNew a v = Std.ExtTreeMap.ofList ((a, v) :: l) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  rw [Std.ExtTreeMap.getElem?_insertIfNew, Std.ExtTreeMap.ofList_cons]
  by_cases h : compare a k = .eq
  · have eq : a = k := Std.LawfulEqCmp.eq_of_compare h
    subst k
    simp only [Std.ReflCmp.compare_self, true_and]
    rw [Std.ExtTreeMap.ofList_eq_insertMany_empty]
    simp only [Std.ExtTreeMap.getElem?_insertMany_list, Std.ExtTreeMap.getElem?_insert,
      Std.ExtTreeMap.getElem?_empty, Option.or_none, Std.ReflCmp.compare_self, ite_true]
    simp only [Std.ExtTreeMap.mem_iff_isSome_getElem?, Std.ExtTreeMap.getElem?_insertMany_list,
      Std.ExtTreeMap.getElem?_empty, Option.or_none]
    cases ho : l.findSomeRev? (fun p => if compare p.1 a = .eq then some p.2 else none) <;>
      simp_all
  · simp [h, Std.ExtTreeMap.ofList_eq_insertMany_empty, Std.ExtTreeMap.getElem?_insertMany_list]

private theorem extTreeMap_foldr_eq [Ord α] [DecidableEq α]
    [Std.TransOrd α] [Std.LawfulEqOrd α] (l : List (α × β)) :
    l.foldr
      (fun (k, v) maps => List.flatMap (fun m => [m, Std.ExtTreeMap.insertIfNew m k v]) maps)
      [(∅ : Std.ExtTreeMap α β)] = l.sublists.map (Std.ExtTreeMap.ofList ·) := by
  induction l with
  | nil => simp [List.sublists]
  | cons a l ih =>
    rcases a with ⟨k, v⟩
    simp only [List.sublists, List.foldr_cons] at ih ⊢
    rw [ih, List.flatMap_map, List.map_flatMap]
    simp [insertIfNew_extTreeMap_ofList]

instance instEnumerationForExtTreeMap [Ord α]
  [DecidableEq α] [DecidableEq β]
  [Veil.Enumeration α] [Veil.Enumeration β]
  [Std.TransOrd α]
  [Std.LawfulEqOrd α]
  : Veil.Enumeration (Std.ExtTreeMap α β) where
  allValues :=
    let pairs := Veil.List.dedup (Veil.Enumeration.allValues (α := α × β))
    -- A later pair for the same key retains its value in each sublist.
    pairs.foldr
      (fun (k, v) maps => List.flatMap (fun m => [m, Std.ExtTreeMap.insertIfNew m k v]) maps) [∅]
  complete := by
    intro m
    rw [extTreeMap_foldr_eq, List.mem_map]
    let pairs := Veil.List.dedup (Veil.Enumeration.allValues (α := α × β))
    let l := pairs.filter (· ∈ m.toList)
    refine ⟨l, Veil.List.mem_sublists.mpr List.filter_sublist, ?_⟩
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    have hmem_toList : ∀ x ∈ l, x ∈ m.toList := fun x hx => by
      have := (List.mem_filter.mp hx).2; simp only [decide_eq_true_eq] at this; exact this
    have hl_nodup : l.Nodup := Veil.List.nodup_filter _ (Veil.List.nodup_dedup _)
    have hdistinct : l.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
      rw [List.pairwise_iff_forall_sublist]
      intro a b hab
      have ha := hmem_toList a (hab.subset (by simp))
      have hb := hmem_toList b (hab.subset (by simp))
      have hab_ne : a ≠ b := by
        intro heq; subst heq
        have : [a, a].Nodup := List.Sublist.nodup hab hl_nodup
        simp [List.nodup_cons] at this
      intro heq
      have hx' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp ha
      have hy' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hb
      have hget : m[a.1]? = m[b.1]? := Std.ExtTreeMap.getElem?_congr heq
      rw [hx', hy'] at hget
      exact hab_ne (Prod.ext (Std.LawfulEqCmp.eq_of_compare heq) (by simp at hget; exact hget))
    cases hm : m[k]? with
    | none =>
      rw [Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false]
      simp only [List.contains_eq_any_beq, List.any_eq_false, List.mem_map, beq_iff_eq]
      intro p hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hget := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (hmem_toList q hq)
      intro heq; rw [heq, hget] at hm; grind
    | some v =>
      have hmem : (k, v) ∈ m.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hm
      have hl_mem : (k, v) ∈ l := List.mem_filter.mpr ⟨Veil.List.mem_dedup.mpr (Veil.Enumeration.complete _), by simp only [decide_eq_true_eq]; exact hmem⟩
      rw [Std.ExtTreeMap.getElem?_ofList_of_mem (Std.ReflCmp.compare_self) hdistinct hl_mem]

/-!
`Inhabited` instances
-/

instance [Inhabited β] : Inhabited (Veil.CanonicalField α β) where
  default := Veil.IteratedArrow.curry fun _ => default

/-!
`ToJson` instances
-/

-- We make these high priority so typeclass inference doesn't get into strange
-- loops trying to figure them out via the lifting of `ToJson` for fields
attribute [scoped instance high] instToJsonBool
attribute [scoped instance high] instToJsonNat
attribute [scoped instance high] instToJsonInt
attribute [scoped instance high] instToJsonString

scoped instance : ToJson (Fin n) where
  toJson := fun f => toJson f.val

scoped instance (priority := low) reprOfUnrepresentable : Repr α where
  reprPrec _ _ := "<unrepresentable>"

scoped instance (priority := low) jsonOfRepr [Repr α] : ToJson α where
  toJson := fun a => Json.str (toString (repr a))

-- NOTE: Mathlib has this but Veil's dependencies do not
/-- A subtype displays as its value, e.g. a quorum as the set it is. -/
scoped instance [ToJson α] {P : α → Prop} : ToJson (Subtype P) where
  toJson x := toJson x.val

/-! The concrete field representations below display their logical contents (the entries of the
map, the members of the set), as the finite functions they represent do, not their storage. -/

def ArrayAsFinmap.entries [inst : FinEncodable α] (m : ArrayAsFinmap α β) : Array (α × β) :=
  Array.ofFn fun i => (inst.equiv.symm i, m.val[i.val]'(m.property ▸ i.isLt))

def ArrayAsFinset.members [inst : FinEncodable α] (s : ArrayAsFinset α) : Array α :=
  Fin.foldl inst.card (fun out i =>
    if s.val[i.val]'(s.property ▸ i.isLt) then out.push (inst.equiv.symm i) else out) #[]

def BitVecAsFinmap.entries [inst : FinEncodable α] [FinEncodable β] [Inhabited β]
    (m : BitVecAsFinmap α β) : Array (α × β) :=
  Array.ofFn fun i =>
    let k := inst.equiv.symm i
    (k, FinmapLike.get m k)

instance [FinEncodable α] [Repr α] [Repr β] : Repr (ArrayAsFinmap α β) where
  reprPrec m _ := ValueDisplay.mapFormat m.entries.toList

instance [FinEncodable α] [ToJson α] [ToJson β] : ToJson (ArrayAsFinmap α β) where
  toJson m := ValueDisplay.mapJson toJson toJson m.entries

instance [FinEncodable α] [Display α] [Display β] : Display (ArrayAsFinmap α β) where
  display m := ValueDisplay.mapJson Display.display Display.display m.entries

instance [FinEncodable α] [Repr α] : Repr (ArrayAsFinset α) where
  reprPrec s _ := ValueDisplay.setFormat s.members.toList

instance [FinEncodable α] [ToJson α] : ToJson (ArrayAsFinset α) where
  toJson s := ValueDisplay.setJson toJson s.members

instance [FinEncodable α] [Display α] : Display (ArrayAsFinset α) where
  display s := ValueDisplay.setJson Display.display s.members

instance [FinEncodable α] [FinEncodable β] [Inhabited β] [Repr α] [Repr β] :
    Repr (BitVecAsFinmap α β) where
  reprPrec m _ := ValueDisplay.mapFormat m.entries.toList

instance [FinEncodable α] [FinEncodable β] [Inhabited β] [ToJson α] [ToJson β] :
    ToJson (BitVecAsFinmap α β) where
  toJson m := ValueDisplay.mapJson toJson toJson m.entries

instance [FinEncodable α] [FinEncodable β] [Inhabited β] [Display α] [Display β] :
    Display (BitVecAsFinmap α β) where
  display m := ValueDisplay.mapJson Display.display Display.display m.entries

def finiteFunctionJson {α : Type u} {β : Type v} [Enumeration α]
    (encKey : α → Json) (encValue : β → Json) (f : α → β) : Json :=
  ValueDisplay.mapJson encKey encValue
    ((Enumeration.allValues (α := α)).toArray.map fun a => (a, f a))

def finitePredicateJson {α : Type u} [Enumeration α]
    (enc : α → Json) (f : α → Bool) : Json :=
  ValueDisplay.setJson enc <|
    (Enumeration.allValues (α := α)).foldl (fun out a => if f a then out.push a else out) #[]

/-- ToJson for curried finite functions: uncurry and use the product instance. -/
scoped instance (priority := high) finFunctionToJsonCurry (α₁ : Type u) (α₂ : Type v) (β : Type w)
    [ToJson α₁] [Enumeration α₁] [ToJson α₂] [Enumeration α₂] [ToJson β]
    [inst : ToJson (α₁ × α₂ → β)] : ToJson (α₁ → α₂ → β) where
  toJson := fun f => inst.toJson (fun (x, y) => f x y)

/-- ToJson for finite functions: the map of all input/output pairs. A function of several arguments
is uncurried by `finFunctionToJsonCurry`, so its keys are tuples. -/
scoped instance (priority := low) finFunctionToJson (α : Type u) (β : Type v)
    [ToJson α] [Enumeration α] [ToJson β] : ToJson (α → β) where
  toJson := finiteFunctionJson toJson toJson

/-- ToJson for boolean predicates: the set of the elements where the predicate is true. -/
scoped instance (priority := high) essentiallyFinSetToJson (α : Type u)
    [ToJson α] [Enumeration α] : ToJson (α → Bool) where
  toJson := finitePredicateJson toJson

/-- Display for finite functions and predicates, as their `ToJson` above. -/
instance (priority := high) finFunctionDisplayCurry (α₁ : Type u) (α₂ : Type v) (β : Type w)
    [Display α₁] [Enumeration α₁] [Display α₂] [Enumeration α₂] [Display β]
    [inst : Display (α₁ × α₂ → β)] : Display (α₁ → α₂ → β) where
  display := fun f => inst.display (fun (x, y) => f x y)

instance (priority := low) finFunctionDisplay (α : Type u) (β : Type v)
    [Display α] [Enumeration α] [Display β] : Display (α → β) where
  display := finiteFunctionJson Display.display Display.display

instance (priority := high) essentiallyFinSetDisplay (α : Type u)
    [Display α] [Enumeration α] : Display (α → Bool) where
  display := finitePredicateJson Display.display

scoped instance jsonOfTreeSet [Ord α] [ToJson α] : ToJson (Std.TreeSet α) where
  toJson s := ValueDisplay.setJson toJson s.toArray

scoped instance jsonOfTreeMap [Ord α] [ToJson α] [ToJson β] : ToJson (Std.TreeMap α β) where
  toJson m := ValueDisplay.mapJson toJson toJson m.toArray

scoped instance jsonOfExtTreeSet [Ord α] [ToJson α] [Std.TransOrd α] : ToJson (Std.ExtTreeSet α) where
  toJson s := ValueDisplay.setJson toJson s.toArray

scoped instance jsonOfExtTreeMap [Ord α] [ToJson α] [ToJson β] [Std.TransOrd α] : ToJson (Std.ExtTreeMap α β) where
  toJson m := ValueDisplay.mapJson toJson toJson m.toArray

scoped instance jsonOfHashSet [BEq α] [Hashable α] [ToJson α] : ToJson (Std.HashSet α) where
  toJson s := ValueDisplay.setJson toJson s.toArray

scoped instance jsonOfHashMap [BEq α] [Hashable α] [ToJson α] [ToJson β] : ToJson (Std.HashMap α β) where
  toJson m := ValueDisplay.mapJson toJson toJson m.toArray

instance [Ord α] [Display α] : Display (Std.TreeSet α) where
  display s := ValueDisplay.setJson Display.display s.toArray

instance [Ord α] [Display α] [Display β] : Display (Std.TreeMap α β) where
  display m := ValueDisplay.mapJson Display.display Display.display m.toArray

instance [Ord α] [Display α] [Std.TransOrd α] : Display (Std.ExtTreeSet α) where
  display s := ValueDisplay.setJson Display.display s.toArray

instance [Ord α] [Display α] [Display β] [Std.TransOrd α] : Display (Std.ExtTreeMap α β) where
  display m := ValueDisplay.mapJson Display.display Display.display m.toArray

instance [BEq α] [Hashable α] [Display α] : Display (Std.HashSet α) where
  display s := ValueDisplay.setJson Display.display s.toArray

instance [BEq α] [Hashable α] [Display α] [Display β] : Display (Std.HashMap α β) where
  display m := ValueDisplay.mapJson Display.display Display.display m.toArray


end Veil
