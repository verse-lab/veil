module

public import Veil.Util.DecidableQuantifiers
public import Veil.Util.Equiv
public import Veil.Util.List
public meta import Veil.Frontend.DSL.Module.Names
public import Veil.Util.Deriving
public meta import Veil.Util.EnumList
public meta import Veil.Util.Tactics
public import Std.Data.TreeMap.Lemmas
public import Std.Data.TreeSet.Lemmas
public import Std.Data.ExtTreeSet.Lemmas

@[expose] public section

/-! # Reification of Types of State Fields -/

namespace Veil

open scoped Veil.TermReduce

section IteratedProd

/-- This always has a `Unit` at the end. -/
abbrev IteratedProd (ts : List Type) : Type :=
  ts.foldr Prod Unit

def IteratedProd.default {ts : List Type} {T : Type → Type} (default : ∀ (ty : Type), T ty) : IteratedProd (ts.map T) :=
  match ts with
  | [] => ()
  | t :: _ => (default t, IteratedProd.default default)

def IteratedProd.singleton {t : Type} (a : t) : IteratedProd [t] := (a, ())

def IteratedProd.nth {ts : List Type} (i : Fin ts.length) (a : IteratedProd ts) : ts[i] :=
  match ts, i with
  | _ :: _, ⟨0, _⟩ => a.fst
  | _ :: _, ⟨Nat.succ i, h⟩ => IteratedProd.nth ⟨i, Nat.le_of_succ_le_succ h⟩ a.snd

def IteratedProd.append {ts1 ts2 : List Type}
  (p1 : IteratedProd ts1) (p2 : IteratedProd ts2) : IteratedProd (ts1 ++ ts2) :=
  match ts1, p1 with
  | [], _ => p2
  | _ :: _, (a, p1) => (a, IteratedProd.append p1 p2)

instance : HAppend (IteratedProd ts1) (IteratedProd ts2) (IteratedProd (ts1 ++ ts2)) where
  hAppend := IteratedProd.append

/-- Not sure if this is actually "fold". -/
def IteratedProd.fold {ts : List Type} {T₁ : Type → Type} {T₂ : Type → Sort u}
  (codomain : T₂ Unit)
  (prod : ∀ {tya tyb : Type}, T₁ tya → T₂ tyb → T₂ (tya × tyb))
  (elements : IteratedProd (ts.map T₁)) : T₂ (IteratedProd ts) :=
  match ts, elements with
  | [], _ => codomain
  | _ :: _, (lis, elements) => prod lis <| IteratedProd.fold codomain prod elements

def IteratedProd.map {ts : List Type} {T₁ T₂ : Type → Type}
  (map : ∀ {ty : Type}, T₁ ty → T₂ ty)
  (elements : IteratedProd (ts.map T₁)) : IteratedProd (ts.map T₂) :=
  match ts, elements with
  | [], _ => ()
  | _ :: _, (lis, elements) => (map lis, IteratedProd.map map elements)

def IteratedProd.zipWith {ts : List Type} {T₁ T₂ T₃ : Type → Type}
  (elements₁ : IteratedProd (ts.map T₁))
  (elements₂ : IteratedProd (ts.map T₂))
  (zip : ∀ {ty : Type}, T₁ ty → T₂ ty → T₃ ty) : IteratedProd (ts.map T₃) :=
  match ts, elements₁, elements₂ with
  | [], _, _ => ()
  | _ :: _, (e₁, elements₁), (e₂, elements₂) =>
    (zip e₁ e₂, IteratedProd.zipWith elements₁ elements₂ zip)

def IteratedProd.zip {ts : List Type} {T₁ T₂ : Type → Type}
  (elements₁ : IteratedProd (ts.map T₁))
  (elements₂ : IteratedProd (ts.map T₂)) :=
  IteratedProd.zipWith elements₁ elements₂ Prod.mk

def IteratedProd.zipWithM [Monad m] {ts : List Type} {T₁ T₂ T₃ : Type → Type}
  (elements₁ : IteratedProd (ts.map T₁))
  (elements₂ : IteratedProd (ts.map T₂))
  (zip : ∀ {ty : Type}, T₁ ty → T₂ ty → m (T₃ ty)) : m (IteratedProd (ts.map T₃)) :=
  match ts, elements₁, elements₂ with
  | [], _, _ => pure ()
  | _ :: _, (e₁, elements₁), (e₂, elements₂) => do
    let e ← zip e₁ e₂
    let elements ← IteratedProd.zipWithM elements₁ elements₂ zip
    pure (e, elements)

-- TODO does this really implement lazy & cacheable evaluation?
def IteratedProd.cartesianProduct {ts : List Type}
  (elements : IteratedProd (ts.map (Unit → List ·))) :=
  IteratedProd.fold [()] (List.product <| · ()) elements

end IteratedProd

section EfficientIteratedProd

/-- A slightly more efficient representation of `IteratedProd` that does not
have a `Unit` at the end. -/
abbrev IteratedProd' (ts : List Type) : Type :=
  match ts with
  | [] => Unit
  | [t] => t
  | t :: ts' => t × IteratedProd' ts'

def IteratedProd.toIteratedProd' {ts : List Type}
  (a : IteratedProd ts) : IteratedProd' ts :=
  match ts, a with
  | [], _ => ()
  | [_], (x, _) => x
  | _ :: _ :: _, (x, xs) => (x, IteratedProd.toIteratedProd' xs)

def IteratedProd.ofIteratedProd' {ts : List Type}
  (a : IteratedProd' ts) : IteratedProd ts :=
  match ts, a with
  | [], _ => ()
  | [_], x => (x, ())
  | _ :: _ :: _, (x, xs) => (x, IteratedProd.ofIteratedProd' xs)

def IteratedProd'.equiv {ts : List Type} : IteratedProd ts ≃ IteratedProd' ts where
  toFun := IteratedProd.toIteratedProd'
  invFun := IteratedProd.ofIteratedProd'
  left_inv := by
    simp [Function.LeftInverse]
    induction ts with
    | nil => intros ; rfl
    | cons t ts ih =>
      rintro ⟨x, xs⟩ ; rcases ts with _ | ⟨_, _⟩ <;> try rfl
      simp [IteratedProd.toIteratedProd', IteratedProd.ofIteratedProd'] ; exact congrArg (Prod.mk x) (ih xs)
  right_inv := by
    simp [Function.RightInverse, Function.LeftInverse]
    induction ts with
    | nil => intros ; rfl
    | cons t ts ih =>
      intro a ; rcases ts with _ | ⟨_, _⟩ <;> try rfl
      rcases a with ⟨x, xs⟩
      simp [IteratedProd.toIteratedProd', IteratedProd.ofIteratedProd'] ; apply ih

end EfficientIteratedProd

section IteratedArrow

/-- An iterated function type. This is explicitly recursive and reducible so
low-transparency elaboration can expose its arrow structure without unfolding
`List.foldr`. -/
@[reducible] def IteratedArrow (codomain : Type) : List Type → Type
  | [] => codomain
  | t :: ts => t → IteratedArrow codomain ts

def IteratedArrow.curry {codomain : Type} {ts : List Type}
  (k : (IteratedProd ts) → codomain) : IteratedArrow codomain ts :=
  match ts with
  | [] => k ()
  | t :: _ =>
    fun (x : t) => IteratedArrow.curry (fun xs => k (x, xs))

def IteratedArrow.uncurry {codomain : Type} {ts : List Type}
  (f : IteratedArrow codomain ts) (args : IteratedProd ts) : codomain :=
  match ts, f, args with
  | [], f, () => f
  | _ :: _, f, (x, xs) => IteratedArrow.uncurry (f x) xs

theorem IteratedArrow.curry_uncurry {codomain : Type} {ts : List Type}
  (a : IteratedArrow codomain ts) :
  IteratedArrow.curry (fun args => a.uncurry args) = a := by
  induction ts with
  | nil => simp [IteratedArrow.curry, IteratedArrow.uncurry]
  | cons t ts ih =>
    simp [IteratedArrow.curry, IteratedArrow.uncurry]
    funext x ; specialize ih (a x) ; rw [ih]

theorem IteratedArrow.uncurry_curry {codomain : Type} {ts : List Type}
  (k : (IteratedProd ts) → codomain) :
  IteratedArrow.uncurry (IteratedArrow.curry k) = k := by
  funext args
  induction ts with
  | nil => simp [IteratedProd] at k args ; simp [IteratedArrow.curry, IteratedArrow.uncurry]
  | cons t ts ih =>
    simp [IteratedProd] at k args
    rcases args with ⟨a, args⟩
    simp [IteratedArrow.curry, IteratedArrow.uncurry, ih]

end IteratedArrow

section IteratedProd

-- NOTE: this should have some effect like deforestation, compared to using
-- `cartesianProduct` directly
-- TODO this might be too ... specific? or for monad?
def IteratedProd.foldMap {α : Type} {ts : List Type}
  (init : α) (f : IteratedArrow (α → α) ts)
  (elements : IteratedProd <| ts.map (Unit → List ·)) : α :=
  match ts, elements with
  | [], _ => f init
  | _ :: _, (lis, elements) =>
    let liss := lis ()
    liss.foldl (init := init) fun a b =>
      IteratedProd.foldMap a (f b) elements

theorem IteratedProd.foldMap_eq_cartesianProduct {α : Type} {ts : List Type}
  (init : α) (f : IteratedArrow (α → α) ts) (g : α → IteratedProd ts → α)
  (eq : ∀ a p, f.uncurry p a = g a p)
  (elements : IteratedProd <| ts.map (Unit → List ·)) :
  IteratedProd.foldMap init f elements =
    elements.cartesianProduct.foldl (init := init) g := by
  induction ts generalizing init with
  | nil => simp [IteratedProd.foldMap, IteratedProd.cartesianProduct, IteratedProd.fold] ; apply eq
  | cons t ts ih =>
    rcases elements with ⟨lis, elements⟩
    simp [IteratedProd.foldMap, IteratedProd.cartesianProduct, IteratedProd.fold, ih]
    generalize (fold [()] (fun {tya tyb} x => (x ()).product) elements) = subprods
    generalize (lis ()) = lis'
    induction lis' generalizing init with
    | nil => rfl
    | cons x lis' ih =>
      simp only [List.product, List.flatMap_cons, List.foldl_cons]
      erw [List.foldl_append, List.foldl_map]
      simp only [List.product] at ih
      rw [ih]
      congr 1
      exact congrArg (fun h => List.foldl h init subprods) (funext fun a => funext fun p => eq a (x, p))

def IteratedProd.allComplete {ts : List Type} (elements : IteratedProd (ts.map (Unit → List ·))) : Prop :=
  elements.fold True (fun lis acc => (∀ a, a ∈ lis ()) ∧ acc)

theorem IteratedProd.cartesianProduct_complete {ts : List Type}
    {elements : IteratedProd (ts.map (Unit → List ·))}
    (h : elements.allComplete) (p : IteratedProd ts) : p ∈ elements.cartesianProduct := by
  induction ts with
  | nil => cases p; exact List.mem_cons_self
  | cons t ts ih =>
    rcases elements with ⟨e, rest⟩
    rcases p with ⟨a, p⟩
    change (a, p) ∈ (e ()).product (IteratedProd.cartesianProduct rest)
    simp only [List.product, List.mem_flatMap, List.mem_map]
    exact ⟨a, h.1 a, p, ih h.2 p, rfl⟩

theorem IteratedProd.foldMap_complete {α : Type} {ts : List Type}
    {f : IteratedArrow (List α → List α) ts}
    {elements : IteratedProd (ts.map (Unit → List ·))}
    {mk : IteratedProd ts → α}
    (hf : ∀ (p : IteratedProd ts) (acc : List α), f.uncurry p acc = mk p :: acc)
    (hcomplete : elements.allComplete) (p : IteratedProd ts) :
    mk p ∈ IteratedProd.foldMap ([] : List α) f elements := by
  rw [IteratedProd.foldMap_eq_cartesianProduct _ _ (fun acc p => mk p :: acc) (by intro a p; rw [hf])]
  simp only [List.foldl_flip_cons_eq_append, List.append_nil, List.mem_reverse, List.mem_map]
  exact ⟨p, cartesianProduct_complete hcomplete p, rfl⟩

-- TODO any existing way to define this kind of shortcutting comparison function?
-- maybe something like `fold₂`? or use thunks?
def IteratedProd.patCmp {ts : List Type} {T : Type → Type}
  (cmp : ∀ {ty : Type} [DecidableEq ty], T ty → ty → Bool)
  (dec : IteratedProd (ts.map DecidableEq))
  (po : IteratedProd (ts.map T)) (p : IteratedProd ts) : Bool :=
  match ts, po, p with
  | [], (), () => true
  | _ :: _, (o, po'), (x, p') =>
    (@cmp _ dec.1 o x) && IteratedProd.patCmp cmp dec.2 po' p'

theorem IteratedProd.map_DecidableEq_eq {ts : List Type}
  (dec dec' : IteratedProd (ts.map DecidableEq)) : dec = dec' := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases dec with ⟨d, dec⟩ ; rcases dec' with ⟨d', dec'⟩
    exact Prod.ext (Subsingleton.elim _ _) (ih _ _)

macro "infer_instance_for_iterated_prod" : tactic =>
  `(tactic| repeat' (first | infer_instance | constructor ))

open Lean in
macro "dsimp_state_representation" : tactic =>
  `(tactic| (try dsimp only [$fieldConcreteDispatcher:ident]) <;> (try dsimp only [$fieldAbstractDispatcher:ident]) <;>
   (try dsimp only [$instFieldRepresentation:ident]) <;> (try dsimp only [$instAbstractFieldRepresentation:ident]) <;>
   (try dsimp only [$(mkIdent ``IteratedProd'):ident, $(mkIdent `State.Label.toDomain):ident, $(mkIdent `State.Label.toCodomain):ident, $(mkIdent ``id):ident]) <;>
   (try dsimp))
open Lean in
macro "infer_instance_for_iterated_prod'" : tactic =>
  `(tactic| dsimp_state_representation <;> infer_instance)

end IteratedProd

section Enumeration

/-- A complete executable list of values. Order and duplicates are preserved. -/
class Enumeration (α : Type u) where
  allValues : List α
  complete : ∀ a : α, a ∈ allValues

@[inline, instance_reducible]
def Enumeration.ofEquiv (α : Type u) {β : Type v} [inst : Enumeration α] (h : α ≃ β) : Enumeration β where
  allValues := inst.allValues.map h
  complete := by simp ; intro b ; exists (h.symm b) ; simp ; apply inst.complete

attribute [grind ←] Enumeration.complete

/-!
Here only gives some basic instances. More complicated ones should be
found in `Veil.Frontend.Std`.
-/

instance : Enumeration Empty where
  allValues := []
  complete := by intro a; cases a

instance : Enumeration PUnit where
  allValues := [PUnit.unit]
  complete := by simp

instance : Enumeration Bool where
  allValues := [true, false]
  complete := by simp

instance {n : Nat} : Enumeration (Fin n) where
  allValues := List.finRange n
  complete := by simp

-- NOTE: There is an enumration of `BitVec` in Lean 4.32, but prefer `finRange` here for runtime enumeration:
-- `((0 : BitVec n)...*).toList` recomputes 2^n and performs modular arithmetic at each step.
-- Here 2^n is computed once, and the compiler erases the `BitVec.ofFin` conversion.
instance (n : Nat) : Enumeration (BitVec n) where
  allValues := (List.finRange (2 ^ n)).map BitVec.ofFin
  complete := by
    intro bv
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨bv.toFin, BitVec.ofFin_toFin bv⟩

instance [inst : Enumeration α] : Enumeration (Option α) where
  allValues := none :: inst.allValues.map some
  complete := by intro x ; rcases x <;> grind

instance {α β} [insta : Enumeration α] [instb : Enumeration β] : Enumeration (α × β) where
  allValues := List.product insta.allValues instb.allValues
  complete := by simp ; grind

instance {α β} [insta : Enumeration α] [instb : Enumeration β] : Enumeration (Sum α β) where
  allValues := (insta.allValues.map Sum.inl) ++ (instb.allValues.map Sum.inr)
  complete := by intro a; cases a <;> simp [Enumeration.complete]

instance [inst : Enumeration α] (p : α → Prop) [DecidablePred p] : Enumeration { x // p x } where
  allValues := inst.allValues.filterMap fun x => if h : p x then some ⟨x, h⟩ else none
  complete := by simp ; grind

/-! Lawful-order instances for `Subtype`, lifted through `.val` like core's `Ord (Subtype P)`
(`Init/Data/Subtype/OrderExtra.lean`).

NOTE: Lean does not provide them (checked up to 4.34): delete these four once it does. -/

instance {α : Type u} {P : α → Prop} [Ord α] [Std.ReflOrd α] : Std.ReflOrd (Subtype P) where
  compare_self {a} := Std.ReflOrd.compare_self (a := a.val)

instance {α : Type u} {P : α → Prop} [Ord α] [Std.OrientedOrd α] : Std.OrientedOrd (Subtype P) where
  eq_swap {a b} := Std.OrientedOrd.eq_swap (a := a.val) (b := b.val)

instance {α : Type u} {P : α → Prop} [Ord α] [Std.TransOrd α] : Std.TransOrd (Subtype P) where
  isLE_trans {a b c} := Std.TransOrd.isLE_trans (a := a.val) (b := b.val) (c := c.val)

instance {α : Type u} {P : α → Prop} [Ord α] [Std.LawfulEqOrd α] : Std.LawfulEqOrd (Subtype P) where
  eq_of_compare h := Subtype.ext (Std.LawfulEqOrd.eq_of_compare h)

instance {β : α → Type v} [insta : Enumeration α] [instb : ∀ a, Enumeration (β a)] : Enumeration (Sigma β) where
  allValues := insta.allValues.flatMap fun a => (instb a).allValues.map <| Sigma.mk a
  complete := by simp ; grind

def Enumeration.Pi.enum [insta : Enumeration α] [DecidableEq α] (β : α → Type v) [instb : ∀ a, Enumeration (β a)] : List (∀ a, β a) :=
  (Veil.List.pi insta.allValues fun x => (instb x).allValues).map (fun f x => f x (insta.complete x))

instance [insta : Enumeration α] [DecidableEq α] {β : α → Type v} [instb : ∀ a, Enumeration (β a)] : Enumeration (∀ a, β a) where
  allValues := (Enumeration.Pi.enum β)
  complete := by intro f ; simp [Enumeration.Pi.enum, Veil.List.mem_pi] ; exists (fun x _ => f x) ; simp ; grind

instance (l : List α) : Enumeration ({ a : α // a ∈ l }) where
  allValues := l.attach
  complete := by grind

instance [DecidableEq α] [Hashable α] (s : Std.HashSet α) : Enumeration ({ a : α // a ∈ s }) where
  allValues := s.toList.attachWith (fun a => a ∈ s) (by simp)
  complete := by grind

instance [DecidableEq α] [Hashable α] (s : Std.HashMap α β) : Enumeration ({ a : α // a ∈ s }) where
  allValues := s.keys.attachWith (fun a => a ∈ s) (by simp)
  complete := by simp

instance {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (s : Std.TreeSet α cmp) : Enumeration ({ a : α // a ∈ s }) where
  allValues := s.toList.attachWith (fun a => a ∈ s) (by simp)
  complete := by simp

instance {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (s : Std.TreeMap α β cmp) : Enumeration ({ a : α // a ∈ s }) where
  allValues := s.keys.attachWith (fun a => a ∈ s) (by simp)
  complete := by simp

instance {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (s : Std.ExtTreeSet α cmp) : Enumeration ({ a : α // a ∈ s }) where
  allValues := s.toList.attachWith (fun a => a ∈ s) (by simp)
  complete := by simp

instance {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (s : Std.ExtTreeMap α β cmp) : Enumeration ({ a : α // a ∈ s }) where
  allValues := s.keys.attachWith (fun a => a ∈ s) (by simp)
  complete := by simp

/-!
Decide quantified propositions directly over the complete candidate list.

These are `@[macro_inline]` for the same reason as the instances in
`Veil.Util.DecidableQuantifiers`: each call site then gets its own copy of `List.all` / `List.any`
with the predicate compiled in, instead of calling `List.decidableBAll` with a closure.
-/

@[macro_inline] scoped instance {α : Type u} [inst : Enumeration α] {p : α → Prop} [DecidablePred p] :
    Decidable (∀ a, p a) :=
  decidable_of_iff (inst.allValues.all (fun a => decide (p a)) = true) <| by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h a => h a (inst.complete a), fun h a _ => h a⟩

@[macro_inline] scoped instance {α : Type u} [inst : Enumeration α] {p : α → Prop} [DecidablePred p] :
    Decidable (∃ a, p a) :=
  decidable_of_iff (inst.allValues.any (fun a => decide (p a)) = true) <| by
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, inst.complete a, h⟩⟩

/-- Decide equality of finite functions by checking their complete domain enumeration. -/
scoped instance [Enumeration α] {β : α → Type v} [∀ a, DecidableEq (β a)] :
    DecidableEq (∀ a, β a) := fun f g =>
  decidable_of_iff (∀ a, f a = g a) ⟨funext, fun h a => congrFun h a⟩

meta section EnumerationDerivingHandler

open Lean Meta Elab Term Command Deriving

/-- Eliminate the intermediate list introduced by a nested constructor enumeration. -/
theorem exists_mapped_candidate {f : α → β} {p : α → Prop} {q : β → Prop} :
    (∃ b, (∃ a, p a ∧ f a = b) ∧ q b) ↔ ∃ a, p a ∧ q (f a) :=
  ⟨fun ⟨_, ⟨a, ha, hab⟩, hb⟩ => ⟨a, ha, hab.symm ▸ hb⟩,
   fun ⟨a, hp, hq⟩ => ⟨f a, ⟨a, hp, rfl⟩, hq⟩⟩

@[no_expose] private def mkAllValuesAndCompleteFromHeader (header : Header) (localInsts fieldNames : Array Name) :
    TermElabM (Term × Term) := do
  -- for the types, knowing the length of `ts` should be enough
  -- Part 1: build `allValues` with `IteratedProd.foldMap`
  let ts ← do
    let hole ← `(_)
    let holes := Array.replicate fieldNames.size hole
    `([$holes:term,*])
  let init ← `(([] : List $(header.targetType)))
  let fieldIdents ← fieldNames.mapM (mkIdent <$> mkFreshUserName ·)
  let f ← do
    let res ← mkIdent <$> mkFreshUserName `res
    `(fun $fieldIdents* $res => ⟨$fieldIdents,*⟩ :: $res)
  let enums ← do
    let arr ← localInsts.mapM fun inst => `(fun (_ : $(mkIdent ``Unit)) => $(mkIdent inst).$(mkIdent `allValues))
    -- NOTE: It seems that Lean does not recognize ``(($arr,*))` as the syntax of a tuple?
    if arr.isEmpty then `($(mkIdent ``PUnit.unit))
    else
      let arr := arr.push (← `($(mkIdent ``PUnit.unit)))
      `(⟨$arr,*⟩)
  let allValues ← `(@$(mkIdent ``IteratedProd.foldMap) _ $ts $init $f $enums)
  -- Part 2: build `complete` proof. Package each field's complete function into
  -- `allComplete`, leaving Cartesian-product recursion to the generic theorem.
  -- In the explicit theorem applications below, `_` supplies the `mk` argument.
  let completeProof ← do
    let allCompleteProof ← localInsts.foldrM (init := mkIdent ``True.intro) fun inst acc =>
      `(⟨$(mkIdent inst).$(mkIdent `complete), $acc⟩)
    if fieldNames.isEmpty then
      let a := mkIdent `a
      `(by
        intro $a:ident ; cases $a:ident
        exact @$(mkIdent ``IteratedProd.foldMap_complete) $(header.targetType) $ts $f $enums _ (fun _ _ => rfl)
          $allCompleteProof ())
    else
      let fieldPats ← fieldIdents.mapM fun id => `(rcasesPat| $id:ident)
      let tupleArgs := fieldIdents.map (fun id => (⟨id.raw⟩ : Term)) |>.push (← `($(mkIdent ``Unit.unit)))
      `(by
        rintro ⟨$fieldPats,*⟩
        exact @$(mkIdent ``IteratedProd.foldMap_complete) $(header.targetType) $ts $f $enums _ (fun _ _ => rfl)
          $allCompleteProof ⟨$tupleArgs,*⟩)
  return (allValues, completeProof)

@[no_expose] def mkEnumerationInstCmdForStructure (declName : Name) : CommandElabM Bool := ForStructure.mkInstCmdTemplate declName fun info indVal header => do
  let fieldNames := info.fieldNames
  let (localInsts, binders') ← mkInstImplicitBindersForFields ``Enumeration indVal header.argNames fieldNames
  let (allValues, completeProof) ← mkAllValuesAndCompleteFromHeader header localInsts fieldNames
  `(instance $header.binders:bracketedBinder* $(binders'.map TSyntax.mk):bracketedBinder* :
      $(mkIdent ``Enumeration) $(header.targetType) where
    $(mkIdent `allValues):ident := $allValues
    $(mkIdent `complete):ident  := $completeProof)

@[no_expose] def mkEnumerationInstCmdGeneralCase (declName : Name) : CommandElabM Bool := do
  let indVal ← getConstInfoInduct declName
  let cmd ← liftTermElabM do
    let instName ← mkInstName ``Enumeration declName
    let header ← mkHeader ``Enumeration 0 indVal
    let auxDefCmd ← do
      let funBinders ← header.binders.mapM bracketedBinderToFunBinder
      let target ← `(($(mkIdent ``Enumeration.ofEquiv) _ (veil_proxy_equiv% $header.targetType) : $(mkIdent ``Enumeration) $header.targetType))
      let defBody ← mkFunSyntax funBinders target
      `(command|@[instance_reducible, instance] def $(mkIdent instName) := remove_unused_args% $defBody)
    pure auxDefCmd
  elabVeilCommand cmd
  return true

@[no_expose] def mkEnumerationInstCmd (declName : Name) : CommandElabM Bool := do
  if ← isEnumType declName then
    -- Generate the constructor list and its lookup/uniqueness proofs.
    let ctorIdxName := declName.mkStr "ctorIdx"
    let enumListName := generatedName `Enumeration declName `enumList
    unless (← getEnv).contains enumListName do
      Veil.Deriving.mkEnumList declName
    let ctorThmName := generatedName `Enumeration declName `enumList_getElem?_ctorIdx_eq
    let x ← liftCoreM <| mkIdent <$> mkFreshUserName `x
    let cmd ← `(command|
      instance : $(mkIdent ``Enumeration) $(mkIdent declName) where
        $(mkIdent `allValues):ident := $(mkIdent enumListName)
        $(mkIdent `complete):ident := by
          intro $x:ident ; rw [$(mkIdent ``List.mem_iff_getElem?):ident]
          exact ⟨$(mkIdent ctorIdxName) $x, $(mkIdent ctorThmName) $x⟩)
    elabVeilCommand cmd
    return true
  orM (mkEnumerationInstCmdForStructure declName) (mkEnumerationInstCmdGeneralCase declName)

@[no_expose] def mkEnumerationHandler := onlyHandleOne mkEnumerationInstCmd

initialize registerDerivingHandler ``Enumeration mkEnumerationHandler

end EnumerationDerivingHandler

end Enumeration

section FinEncodable

/-!
A bijection with `Fin n` supports compact indexing. Specialized instances avoid
the list search used by the generic enumeration-based encoding.
-/

/-- An executable finite encoding with a proved inverse. -/
class FinEncodable (α : Type u) where
  card : Nat
  equiv : α ≃ Fin card

/-- Transfer a finite encoding across an equivalence, preserving its cardinality
and using the existing encoder and decoder. -/
@[inline, instance_reducible]
def FinEncodable.ofEquiv {α : Type u} {β : Type v} [inst : FinEncodable β]
    (e : α ≃ β) : FinEncodable α where
  card := inst.card
  equiv := e.trans inst.equiv

/-- Transfer a full finite encoding across an equivalence with a direct encoding
function. Its agreement with the proxy encoder proves both inverse laws; decoding
uses the proxy's existing inverse. Only the direct encoder survives on the forward
path at runtime. -/
@[inline, instance_reducible]
def FinEncodable.ofEquivWithEnc {α : Type u} {β : Type v} [inst : FinEncodable β]
    (e : α ≃ β) (enc : α → Nat) (h_enc : ∀ a, enc a = (inst.equiv (e a)).val)
    : FinEncodable α where
  card := inst.card
  equiv :=
    let encode (a : α) : Fin inst.card := ⟨enc a, h_enc a ▸ (inst.equiv (e a)).isLt⟩
    have h_encode : ∀ a, encode a = inst.equiv (e a) := fun a => Fin.ext (h_enc a)
    { toFun := encode
      invFun := fun i => e.symm (inst.equiv.symm i)
      left_inv := by intro a; rw [h_encode]; simp
      right_inv := by intro i; rw [h_encode]; simp }

@[instance_reducible]
def Ord.ofFinEncodable (α : Type u) [inst : FinEncodable α] : Ord α where
  compare a b := compare (inst.equiv a) (inst.equiv b)

theorem Std.TransOrd.ofFinEncodable (α : Type u) [inst : FinEncodable α] :
    let _ : Ord α := Ord.ofFinEncodable α
    Std.TransOrd α :=
  let _ : Ord α := Ord.ofFinEncodable α
  { eq_swap := by
      intro a b
      exact Std.OrientedOrd.eq_swap (a := inst.equiv a) (b := inst.equiv b)
    isLE_trans := by
      intro a b c
      exact Std.TransOrd.isLE_trans (a := inst.equiv a) (b := inst.equiv b) (c := inst.equiv c) }

theorem Std.LawfulEqOrd.ofFinEncodable (α : Type u) [inst : FinEncodable α] :
    let _ : Ord α := Ord.ofFinEncodable α
    Std.LawfulEqOrd α :=
  let _ : Ord α := Ord.ofFinEncodable α
  { compare_self := by
      intro a
      exact Std.ReflOrd.compare_self (a := inst.equiv a)
    eq_of_compare := by
      intro a b h
      apply inst.equiv.injective
      exact Std.LawfulEqOrd.eq_of_compare h }

@[always_inline]
instance : FinEncodable Unit where
  card := 1
  equiv := { toFun := fun _ => ⟨0, by decide⟩
             invFun := fun _ => ()
             left_inv := fun _ => rfl
             right_inv := fun i => match i with | ⟨0, _⟩ => rfl }

@[always_inline]
instance : FinEncodable Empty where
  card := 0
  equiv := { toFun := Empty.elim
             invFun := Fin.elim0
             left_inv := fun e => Empty.elim e
             right_inv := fun i => Fin.elim0 i }

@[always_inline]
instance {n : Nat} : FinEncodable (Fin n) where
  card := n
  equiv := delta% Equiv.refl _

/-- `BitVec n` is encoded by its value (`BitVec.toFin`), the same order as its `Enumeration`. -/
@[always_inline]
instance {n : Nat} : FinEncodable (BitVec n) where
  card := 2 ^ n
  equiv := { toFun := BitVec.toFin
             invFun := BitVec.ofFin
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl }

@[always_inline]
instance : FinEncodable Bool where
  card := 2
  equiv :=
    -- NOTE: Without providing proofs, Lean will insert unnecessary `Nat.mod` calls
    { toFun := fun b => bif b then ⟨1, by decide⟩ else ⟨0, by decide⟩
      invFun := fun i => i == ⟨1, by decide⟩
      left_inv := by grind
      right_inv := by grind }

/-- Mixed-radix bound: `a * m + b < n * m` when `a < n` and `b < m`.
    Used by both `FinEncodable` and `FinEncodableInjOnly` product instances. -/
theorem Nat.mixed_radix_lt {a b n m : Nat}
    (ha : a < n) (hb : b < m) : a * m + b < n * m := by
  calc a * m + b < a * m + m := Nat.add_lt_add_left hb _
    _ = (a + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ n * m := Nat.mul_le_mul_right _ ha

/-- Mixed-radix injectivity: if `a * m + b = a' * m + b'` with `b, b' < m`,
    then `a = a'` and `b = b'`. -/
theorem Nat.mixed_radix_inj {a b a' b' m : Nat}
    (hb : b < m) (hb' : b' < m) (h : a * m + b = a' * m + b') : a = a' ∧ b = b' := by
  have ha : a = a' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have := Nat.mixed_radix_lt h1 hb; omega
    · have := Nat.mixed_radix_lt h1 hb'; omega
  subst ha; exact ⟨rfl, by omega⟩

@[inline]
def FinEncodable.encodeProd {α : Type u} {β : Type v} {n m : Nat}
  (fa : α → Fin n) (fb : β → Fin m) (p : α × β) : Fin (n * m) :=
  let (a, b) := p
  let i := fa a
  let j := fb b
  ⟨i.val * m + j.val, Nat.mixed_radix_lt i.isLt j.isLt⟩

/-- `encodeProd` is injective when both components are injective. -/
theorem FinEncodable.encodeProd_inj {α : Type u} {β : Type v} {n m : Nat}
    {fa : α → Fin n} {fb : β → Fin m}
    (ha : Function.Injective fa) (hb : Function.Injective fb)
    {p q : α × β} (h : encodeProd fa fb p = encodeProd fa fb q) : p = q := by
  simp only [encodeProd, Fin.mk.injEq] at h
  have ⟨h1, h2⟩ := Nat.mixed_radix_inj (fb p.2).isLt (fb q.2).isLt h
  have := ha (Fin.ext h1)
  have := hb (Fin.ext h2)
  ext <;> assumption

@[inline]
def FinEncodable.decodeProd {α : Type u} {β : Type v} {n m : Nat}
  (fa : Fin n → α) (fb : Fin m → β) (k : Fin (n * m)) : α × β :=
  have hpos : 0 < m := Nat.pos_of_ne_zero (by
    intro h; simp only [h, Nat.mul_zero] at k; exact Fin.elim0 k)
  have hdiv : k.val / m < n := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    exact k.isLt
  let i : Fin n := ⟨k.val / m, hdiv⟩
  let j : Fin m := ⟨k.val % m, Nat.mod_lt _ hpos⟩
  (fa i, fb j)

theorem FinEncodable.decodeProd_encodeProd {α : Type u} {β : Type v} {n m : Nat}
  (equiva : α ≃ Fin n) (equivb : β ≃ Fin m) (p : α × β) :
  FinEncodable.decodeProd equiva.symm equivb.symm (FinEncodable.encodeProd equiva equivb p) = p := by
  rcases p with ⟨a, b⟩
  have hb := (equivb b).isLt
  have hpos : 0 < m := Nat.zero_lt_of_lt hb
  have heq1 : ((equiva a).val * m + (equivb b).val) / m =
      (equiva a).val := by
    conv => lhs; rw [Nat.add_comm, Nat.mul_comm]
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hb, Nat.zero_add]
  have heq2 : ((equiva a).val * m + (equivb b).val) % m =
      (equivb b).val := by
    conv => lhs; rw [Nat.add_comm, Nat.mul_comm]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  simp only [encodeProd, decodeProd, Prod.mk.injEq]
  constructor <;> rw [Equiv.symm_apply_eq] <;> ext <;> assumption

theorem FinEncodable.encodeProd_decodeProd {α : Type u} {β : Type v} {n m : Nat}
  (equiva : α ≃ Fin n) (equivb : β ≃ Fin m) (k : Fin (n * m)) :
  FinEncodable.encodeProd equiva equivb (FinEncodable.decodeProd equiva.symm equivb.symm k) = k := by
  simp only [encodeProd, decodeProd, Fin.ext_iff, Equiv.apply_symm_apply]
  apply Nat.div_add_mod'

@[inline]
instance [insta : FinEncodable α] [instb : FinEncodable β] : FinEncodable (α × β) where
  card := insta.card * instb.card
  equiv :=
    { toFun := fun p => FinEncodable.encodeProd insta.equiv instb.equiv p
      invFun := fun k => FinEncodable.decodeProd insta.equiv.symm instb.equiv.symm k
      left_inv := FinEncodable.decodeProd_encodeProd insta.equiv instb.equiv
      right_inv := FinEncodable.encodeProd_decodeProd insta.equiv instb.equiv }

@[inline]
instance [insta : FinEncodable α] [instb : FinEncodable β] : FinEncodable (α ⊕ β) where
  card := insta.card + instb.card
  equiv :=
    { toFun := fun
        | Sum.inl a => ⟨(insta.equiv a).val, by have := (insta.equiv a).isLt; omega⟩
        | Sum.inr b => ⟨insta.card + (instb.equiv b).val, by have := (instb.equiv b).isLt; omega⟩
      invFun := fun k =>
        if h : k.val < insta.card then
          Sum.inl (insta.equiv.symm ⟨k.val, h⟩)
        else
          Sum.inr (instb.equiv.symm ⟨k.val - insta.card, by have := k.isLt; omega⟩)
      left_inv := by
        intro x
        cases x
        · simp [(insta.equiv _).isLt]
        · simp [Nat.not_lt_of_le (Nat.le_add_right _ _)]
      right_inv := by
        intro k
        simp only [Fin.ext_iff]
        split_ifs with h <;> simp only [Equiv.apply_symm_apply]; omega }

@[inline]
instance [insta : FinEncodable α] : FinEncodable (Option α) where
  card := insta.card + 1
  equiv :=
    { toFun := fun
        | none => ⟨0, Nat.zero_lt_succ _⟩
        | some a => ⟨(insta.equiv a).val + 1, Nat.add_lt_add_right (insta.equiv a).isLt 1⟩
      invFun := fun k =>
        match k with
        | ⟨0, _⟩ => none
        | ⟨n + 1, h⟩ => some (insta.equiv.symm ⟨n, Nat.lt_of_succ_lt_succ h⟩)
      left_inv := by
        intro x
        cases x <;> simp [Equiv.symm_apply_apply]
      right_inv := by
        intro ⟨k, hk⟩
        cases k <;> simp [Equiv.apply_symm_apply] }

-- NOTE: after inlining, there seems to be no temporary pair allocation
@[inline]
def FinEncodable.encodeNonDepSigma {α : Type u} {β : Type v} {n m : Nat}
  (fa : α → Fin n) (fb : β → Fin m) (p : (_ : α) × β) : Fin (n * m) :=
  match p with
  | ⟨a, b⟩ => FinEncodable.encodeProd fa fb (a, b)

@[inline]
def FinEncodable.decodeNonDepSigma {α : Type u} {β : Type v} {n m : Nat}
  (fa : Fin n → α) (fb : Fin m → β) (k : Fin (n * m)) : (_ : α) × β :=
  let (a, b) := FinEncodable.decodeProd fa fb k
  ⟨a, b⟩

@[inline]
instance instFinEncodableNonDepSigma {α : Type u} {β : Type v} [insta : FinEncodable α] [instb : FinEncodable β] : FinEncodable ((_ : α) × β) where
  card := insta.card * instb.card
  equiv :=
    { toFun := fun p => FinEncodable.encodeNonDepSigma insta.equiv instb.equiv p
      invFun := fun k => FinEncodable.decodeNonDepSigma insta.equiv.symm instb.equiv.symm k
      left_inv := by
        have tmp := FinEncodable.decodeProd_encodeProd insta.equiv instb.equiv
        whnf ; simp [FinEncodable.encodeNonDepSigma, FinEncodable.decodeNonDepSigma]
        grind
      right_inv := by
        have tmp := FinEncodable.encodeProd_decodeProd insta.equiv instb.equiv
        whnf ; simp [FinEncodable.encodeNonDepSigma, FinEncodable.decodeNonDepSigma]
        grind }

theorem FinEncodable.card_ne_0_if_Inhabited [Inhabited α] [inst : FinEncodable α] : inst.card ≠ 0 :=
  if h : inst.card = 0 then
    let fin0 := h ▸ inst.equiv (default : α)
    Fin.elim0 fin0
  else
    Nat.ne_of_gt (Nat.pos_of_ne_zero h)

/-- Generic finite encoding, used when there is no specialized representation. -/
@[instance_reducible]
def FinEncodable.ofEnumeration [Enumeration α] [DecidableEq α] : FinEncodable α where
  card := (Veil.List.dedup (Enumeration.allValues (α := α))).length
  equiv :=
    let l := Veil.List.dedup (Enumeration.allValues (α := α))
    { toFun := fun a => ⟨l.idxOf a, List.idxOf_lt_length_of_mem (by simp [l, Enumeration.complete])⟩
      invFun := fun i => l[i.val]
      left_inv := fun a => List.getElem_idxOf _
      right_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem (Veil.List.nodup_dedup _) i.val i.isLt) }

instance (priority := low) [Enumeration α] [DecidableEq α] : FinEncodable α :=
  FinEncodable.ofEnumeration

meta section FinEncodableDerivingHandler

open Lean Meta Elab Term Command Deriving

theorem enumList_getElem?_ctorIdx_eq_implies_ctorIdx_lt {α : Type u} {l : List α}
  {f : α → Nat} (h : ∀ a : α, l[f a]? = some a) : ∀ a : α, f a < l.length := by grind

scoped syntax (name := finEncodableTerm) "veil_fin_encodable% " term : term

/-- Derive a full encoding using the shared deforested encoder. Dependent fields
require an encoding of their dependent Sigma. Recursive and indexed inductives
are rejected by the proxy machinery. -/
@[no_expose] def mkFinEncodableInstCmdGeneralCase (declName : Name) : CommandElabM Bool := do
  let indVal ← getConstInfoInduct declName
  let cmd ← liftTermElabM do
    let instName ← mkInstName ``FinEncodable declName
    let header ← mkHeader ``FinEncodable 0 indVal
    let funBinders ← header.binders.mapM bracketedBinderToFunBinder
    let target ← `((veil_fin_encodable% $header.targetType :
      $(mkIdent ``FinEncodable) $header.targetType))
    let defBody ← mkFunSyntax funBinders target
    `(command|@[inline, instance_reducible, instance] def $(mkIdent instName) := remove_unused_args% $defBody)
  elabVeilCommand cmd
  return true

@[no_expose] def mkFinEncodableInstCmd (declName : Name) : CommandElabM Bool := do
  if ← isEnumType declName then
    -- Generate the constructor list and its lookup/uniqueness proofs.
    let ctorIdxName := declName.mkStr "ctorIdx"
    let enumListName := generatedName `Enumeration declName `enumList
    unless (← getEnv).contains enumListName do
      Veil.Deriving.mkEnumList declName
    let ctorThmName := generatedName `Enumeration declName `enumList_getElem?_ctorIdx_eq
    let x ← liftCoreM <| mkIdent <$> mkFreshUserName `x
    -- CHECK Will this proof result in huge proof object?
    let cmd ← `(command|
      instance : $(mkIdent ``FinEncodable) $(mkIdent declName) where
        $(mkIdent `card):ident := $(mkIdent ``List.length) $(mkIdent enumListName)
        $(mkIdent `equiv):ident :=
          { $(mkIdent `toFun):ident := fun $x:ident => ⟨$(mkIdent ctorIdxName) $x, $(mkIdent ``enumList_getElem?_ctorIdx_eq_implies_ctorIdx_lt) $(mkIdent ctorThmName) $x⟩
            $(mkIdent `invFun):ident := fun $x:ident => $(mkIdent enumListName)[$x]
            $(mkIdent `left_inv):ident := by
              whnf ; intros ; simp only [$(mkIdent ``Fin.getElem_fin):ident]
              try (rw [$(mkIdent ``List.getElem_eq_iff):ident] ; apply $(mkIdent ctorThmName))
            $(mkIdent `right_inv):ident := by
              whnf ; simp only [$(mkIdent ``Fin.getElem_fin):ident] ; unfold $(mkIdent enumListName) ; dsimp ; decide
          })
    elabVeilCommand cmd
    return true
  mkFinEncodableInstCmdGeneralCase declName

@[no_expose] def mkFinEncodableHandler := onlyHandleOne mkFinEncodableInstCmd

initialize registerDerivingHandler ``FinEncodable mkFinEncodableHandler

end FinEncodableDerivingHandler

end FinEncodable

section FinEncodableInjOnly

/-- Injection-only finite encoding. Weaker than `FinEncodable` — no inverse
    function or surjectivity required. Sufficient for array-indexed maps. -/
class FinEncodableInjOnly (κ : Type u) where
  /-- Upper bound: all encodings are strictly below this value -/
  card : Nat
  /-- Encoding function (bound proof baked into `Fin`) -/
  encode : κ → Fin card
  /-- The encoding is injective -/
  encode_inj : Function.Injective encode

instance (priority := low) [inst : FinEncodable κ] : FinEncodableInjOnly κ where
  card := inst.card
  encode k := inst.equiv k
  encode_inj := inst.equiv.injective

/-- Transfer `FinEncodableInjOnly` across an `Equiv`. Given `e : ProxyType ≃ TargetType`
    and `[FinEncodableInjOnly ProxyType]`, produce `FinEncodableInjOnly TargetType`. -/
@[inline, instance_reducible]
def FinEncodableInjOnly.ofEquiv {β : Type u} [inst : FinEncodableInjOnly β] {α : Type v}
    (e : α ≃ β) : FinEncodableInjOnly α where
  card := inst.card
  encode a := inst.encode (e a)
  encode_inj := by intro a b h; exact e.injective (inst.encode_inj h)

@[always_inline]
instance instFinEncodableInjOnlySum [insta : FinEncodableInjOnly α] [instb : FinEncodableInjOnly β] :
    FinEncodableInjOnly (α ⊕ β) where
  card := insta.card + instb.card
  encode
    | .inl a => ⟨(insta.encode a).val, by have := (insta.encode a).isLt; omega⟩
    | .inr b => ⟨insta.card + (instb.encode b).val, by have := (instb.encode b).isLt; omega⟩
  encode_inj := by
    intro a b h
    cases a <;> cases b <;> simp_all (config := { decide := false }) [Fin.ext_iff]
    · exact insta.encode_inj (Fin.ext ‹_›)
    · have := (insta.encode ‹_›).isLt; omega
    · have := (insta.encode ‹_›).isLt; omega
    · exact instb.encode_inj (Fin.ext (by omega))

@[always_inline]
instance instFinEncodableInjOnlyNonDepSigma [insta : FinEncodableInjOnly α] [instb : FinEncodableInjOnly β] :
    FinEncodableInjOnly ((_ : α) × β) where
  card := insta.card * instb.card
  encode p := FinEncodable.encodeProd insta.encode instb.encode (p.1, p.2)
  encode_inj := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have := FinEncodable.encodeProd_inj insta.encode_inj instb.encode_inj h
    simp [Prod.mk.injEq] at this
    exact Sigma.ext this.1 (heq_of_eq this.2)

/-- Transfer `FinEncodableInjOnly` across an `Equiv`, with a custom (deforested) encoding
    function. `enc` computes the same `Nat` value as the proxy-type's encode — verified by the
    `h_enc` proof, typically `by intro x; cases x <;> rfl`. Proofs are transferred from the
    proxy-type instance (erased at runtime); only `enc` survives compilation. -/
@[inline, instance_reducible]
def FinEncodableInjOnly.ofEquivWithEnc {β : Type u} [inst : FinEncodableInjOnly β] {α : Type v}
    (e : α ≃ β) (enc : α → Nat) (h_enc : ∀ a, enc a = (inst.encode (e a)).val)
    : FinEncodableInjOnly α where
  card := inst.card
  encode a := ⟨enc a, h_enc a ▸ (inst.encode (e a)).isLt⟩
  encode_inj {a₁ a₂} heq := by
    have h : inst.encode (e a₁) = inst.encode (e a₂) :=
      Fin.ext (by simp only [Fin.mk.injEq] at heq; rw [← h_enc, ← h_enc]; exact heq)
    have hh := inst.encode_inj h ; simp at hh ; exact hh

meta section FinEncodingDerivingHandler

open Lean Meta Elab Term Command Deriving
open Lean.Parser.Term (matchAltExpr matchDiscr matchAlt)

private structure FinEncodingDerivingConfig where
  cardName : Name
  encodeName : Name
  ofEquivName : Name
  ofEquivWithEncName : Name

private def fullEncodingConfig : FinEncodingDerivingConfig :=
  ⟨``FinEncodable.card, ``FinEncodable.equiv,
    ``FinEncodable.ofEquiv, ``FinEncodable.ofEquivWithEnc⟩

private def injectionEncodingConfig : FinEncodingDerivingConfig :=
  ⟨``FinEncodableInjOnly.card, ``FinEncodableInjOnly.encode,
    ``FinEncodableInjOnly.ofEquiv, ``FinEncodableInjOnly.ofEquivWithEnc⟩

/-- Generate the cardinality expression for a constructor's fields, matching
    the right-nested Sigma structure that `veil_proxy_equiv%` generates.
    - 0 fields → `(1 : Nat)` (Unit card)
    - 1 field  → `FinEncodableInjOnly.card (κ := τ)`
    - k fields → `card τ₁ * (card τ₂ * (... * card τₖ))` (right-associated) -/
@[no_expose] private def mkCtorCardSyntax (config : FinEncodingDerivingConfig) :
    List Term → TermElabM Term
  | [] => `((1 : Nat))
  | [t] => `(@$(mkIdent config.cardName) $t inferInstance)
  | t :: rest => do
    let restCard ← mkCtorCardSyntax config rest
    `(@$(mkIdent config.cardName) $t inferInstance * $restCard)

/-- Generate the local encoding expression for a constructor's fields.
    Takes paired (fieldIdent, fieldTypeSyntax) to avoid needing to infer types from values.
    - 0 fields → `(0 : Nat)`
    - 1 field  → `(encode f).val`
    - k fields → `encode(f₁).val * tailCard + (encode(f₂).val * ... + encode(fₖ).val)` -/
@[no_expose] private def mkLocalEncodeSyntax (config : FinEncodingDerivingConfig) :
    List (Ident × Term) → TermElabM Term
  | [] => `((0 : Nat))
  | [(f, _)] => `(($(mkIdent config.encodeName) ($f)).val)
  | (f, _) :: rest => do
    let tailCard ← mkCtorCardSyntax config (rest.map Prod.snd)
    let restEnc ← mkLocalEncodeSyntax config rest
    `(($(mkIdent config.encodeName) ($f)).val * $tailCard + $restEnc)

/-- Generate the full encoding with right-nested offset structure, matching
    the right-nested Sum encoding that `veil_proxy_equiv%` generates.
    Produces: `card₀ + (card₁ + (... + (cardₙ₋₁ + localEncode)))` -/
@[no_expose] private def mkFullEncodeSyntax : List Term → Term → TermElabM Term
  | [], localEncode => pure localEncode
  | card :: rest, localEncode => do
    let inner ← mkFullEncodeSyntax rest localEncode
    `($card + $inner)

scoped syntax (name := finEncodableInjOnlyTerm) "veil_fin_encodable_inj_only% " term : term

/-- Close an equality goal `a = b` by `Eq.refl a`, deciding `a ≡ b` with the kernel's
    definitional equality rather than the elaborator's. The deforested encoding's equations
    are such goals: on them the elaborator's `isDefEq` unfolds the proxy instance's `card`
    a number of times exponential in the number of constructors (24 one-field constructors
    exhaust the default heartbeats), while the kernel decides each at once. -/
scoped syntax (name := kernelRflTactic) "veil_kernel_rfl" : tactic

open Lean.Elab.Tactic in
@[tactic kernelRflTactic, no_expose]
def evalKernelRfl : Tactic := fun _ => do
  let goal ← getMainGoal
  goal.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← goal.getType)).eq?
      | throwError "veil_kernel_rfl: expected an equality goal"
    -- The kernel accepts no expression metavariables: instantiate the local context's.
    let lctx ← instantiateLCtxMVars (← getLCtx)
    unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) lctx lhs rhs) do
      throwError "veil_kernel_rfl: the two sides are not definitionally equal{indentExpr lhs}\n\
        and{indentExpr rhs}"
    goal.assign (← mkEqRefl lhs)
  replaceMainGoal []

/-- Elaborate the encoder inside the generated instance's parameter context.
    `exprToSyntax` embeds field types without delaboration, preserving binders, implicit
    arguments, and universe levels. Its assigned metavariables must be consumed here,
    in the same term elaboration, rather than in a later command elaboration. -/
@[no_expose] private def elabFinEncoding (config : FinEncodingDerivingConfig)
    (type : Term) : TermElabM Expr := do
  let (targetType, indVal) ← ProxyType.elabProxyEquiv type none
  let proxyConfig := ProxyType.ProxyEquivConfig.default indVal
  ProxyType.ensureProxyEquiv proxyConfig indVal
  let some (_, levels) := targetType.getAppFn.const? | throwUnsupportedSyntax
  let params := targetType.getAppArgs
  let equiv ← exprToSyntax (← mkAppM ``Equiv.symm
    #[mkAppN (Lean.mkConst proxyConfig.proxyEquivName levels) params])
  -- Collect match arms and constructor cardinalities
  let mut allMatchAlts : Array (TSyntax ``matchAltExpr) := #[]
  let mut prevCtorCards : List Term := []
  for ctorName in indVal.ctors do
    let ctorInfo ← getConstInfoCtor ctorName
    let ctorExpr := mkAppN (Lean.mkConst ctorName levels) params
    let ctorType ← inferType ctorExpr
    let fieldData? ← forallBoundedTelescope ctorType ctorInfo.numFields fun fields _ => do
      let mut names : Array Ident := #[]
      let mut types : Array Term := #[]
      for i in [:fields.size] do
        let field := fields[i]!
        let fieldType ← inferType field
        -- A dependent Sigma does not have a fixed product of field cardinalities.
        -- Use its generic encoding instead, if the corresponding instance exists.
        if fields.any (·.occurs fieldType) then return none
        names := names.push (mkIdent (← mkFreshUserName `_f))
        types := types.push (← exprToSyntax fieldType)
      return some (names, types)
    let some (fieldNameIdents, fieldTypeSyntaxes) := fieldData?
      | return ← elabTerm (← `($(mkIdent config.ofEquivName) $equiv)) none
    -- Compute local encoding for this constructor's fields
    let localEncode ← mkLocalEncodeSyntax config (fieldNameIdents.zip fieldTypeSyntaxes).toList
    -- Build full encoding with right-nested offset
    let fullEncode ← mkFullEncodeSyntax prevCtorCards localEncode
    -- Explicit patterns also bind implicit constructor fields.
    let places := Array.replicate indVal.numParams (← `(term| _))
    let fieldTerms : Array Term := fieldNameIdents.map (⟨·.raw⟩)
    let arm ← `(matchAltExpr| | @$(mkCIdent ctorName) $places* $fieldTerms* => $fullEncode)
    allMatchAlts := allMatchAlts.push arm
    -- Compute this constructor's cardinality for subsequent offsets
    let ctorCard ← mkCtorCardSyntax config fieldTypeSyntaxes.toList
    prevCtorCards := prevCtorCards ++ [ctorCard]
  -- Build the encode function using match
  let alts : Array (TSyntax ``matchAlt) := allMatchAlts.map (⟨·.raw⟩)
  let xIdent := mkIdent (← mkFreshUserName `x)
  let discr ← `(matchDiscr| $xIdent:ident)
  let discrs := #[discr]
  let matchExpr ← `(match $[$discrs],* with $alts:matchAlt*)
  let encFn ← `(fun $xIdent => $matchExpr)
  let result ← elabTerm (← `($(mkIdent config.ofEquivWithEncName) $equiv $encFn
    (by intro x; cases x <;> veil_kernel_rfl))) none
  -- Resolve the proof's synthetic metavariables before `remove_unused_args%`
  -- checks which instance binders are actually needed (including phantom types).
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars result

@[term_elab finEncodableTerm, no_expose]
def elabFinEncodable : TermElab := fun stx _ => do
  let `(veil_fin_encodable% $type) := stx | throwUnsupportedSyntax
  elabFinEncoding fullEncodingConfig type

@[term_elab finEncodableInjOnlyTerm, no_expose]
def elabFinEncodableInjOnly : TermElab := fun stx _ => do
  let `(veil_fin_encodable_inj_only% $type) := stx | throwUnsupportedSyntax
  elabFinEncoding injectionEncodingConfig type

@[no_expose] def mkFinEncodableInjOnlyInstCmdDeforested (declName : Name) : CommandElabM Bool := do
  let indVal ← getConstInfoInduct declName
  let cmd ← liftTermElabM do
    let instName ← mkInstName ``FinEncodableInjOnly declName
    let header ← mkHeader ``FinEncodableInjOnly 0 indVal
    let funBinders ← header.binders.mapM bracketedBinderToFunBinder
    let target ← `((veil_fin_encodable_inj_only% $header.targetType :
      FinEncodableInjOnly $header.targetType))
    let defBody ← mkFunSyntax funBinders target
    `(command|@[instance_reducible, instance] def $(mkIdent instName) := remove_unused_args% $defBody)
  elabVeilCommand cmd
  return true

@[no_expose] def mkFinEncodableInjOnlyInstCmd (declName : Name) : CommandElabM Bool := do
  let ctorIdxName := declName.mkStr "ctorIdx"
  if (← isEnumType declName) && (← getEnv).contains ctorIdxName then
    -- The constructor list gives the bound and recovers the value from its index.
    let enumListName := generatedName `Enumeration declName `enumList
    unless (← getEnv).contains enumListName do Veil.Deriving.mkEnumList declName
    let lookup := mkCIdent (generatedName `Enumeration declName `enumList_getElem?_ctorIdx_eq)
    let idx := mkCIdent ctorIdxName
    let enumList := mkCIdent enumListName
    let enumType := mkCIdent declName
    let cmd ← liftTermElabM do
      let instName ← mkIdent <$> mkInstName ``FinEncodableInjOnly declName
      `(command|
        @[instance_reducible, instance] def $instName : FinEncodableInjOnly $enumType where
          $(mkIdent `card):ident := List.length $enumList
          $(mkIdent `encode):ident := fun x => ⟨$idx x,
            $(mkCIdent ``enumList_getElem?_ctorIdx_eq_implies_ctorIdx_lt) $lookup x⟩
          $(mkIdent `encode_inj):ident := by
            intro x y h
            have hIdx : $idx x = $idx y := congrArg Fin.val h
            have hLookup := congrArg (fun i : Nat => $enumList[i]?) hIdx
            exact Option.some.inj (($lookup x).symm.trans (hLookup.trans ($lookup y))))
    elabVeilCommand cmd
    return true
  mkFinEncodableInjOnlyInstCmdDeforested declName

@[no_expose] def mkFinEncodableInjOnlyHandler := onlyHandleOne mkFinEncodableInjOnlyInstCmd

initialize registerDerivingHandler ``FinEncodableInjOnly mkFinEncodableInjOnlyHandler

end FinEncodingDerivingHandler

end FinEncodableInjOnly

section OptionalTypeclassInstance

/-- For optionally holding a typeclass instance. This can be used where
a typeclass instance may or may not exist. -/
class OptionalTC (tc : Type u) where
  body : Option tc

abbrev OptionalEnumeration := OptionalTC ∘ Enumeration
abbrev OptionalFinEncodable := OptionalTC ∘ FinEncodable

set_option checkBinderAnnotations false in
instance (priority := high) instOptionalTCSome [inst : tc] : OptionalTC tc where
  body := Option.some inst

set_option checkBinderAnnotations false in
instance (priority := low) instOptionalTCNone : OptionalTC tc where
  body := Option.none

namespace OptionalTC

open Lean Elab Command Meta Term

/-- Given `df : ... → (f : T) → IteratedProd ((xs f).map (fun x => OptionalTC (tc x)))`
where `T` is an enum type, this generates an array of `Bool` such that
for each constructor `c : T`, the corresponding `Bool` indicates whether
all `OptionalTC` instances are `some` when applying `df` to `c`. -/
@[no_expose] private meta def genAllSomePredicateCore (dfName : Name) : MetaM (Name × Array Bool) := do
  let dfName ← resolveGlobalConstNoOverloadCore dfName
  let dfInfo ← getConstInfo dfName
  let some dfExpr := dfInfo.value?
    | throwError "{dfName} is not a definition"
  let (labelType, argsSize) ← do
    forallTelescope dfInfo.type fun args _ => do
      let l := args.back!
      let ty ← inferType l
      pure (ty, args.size)
  let some labelTypeName := labelType.constName?
    | throwError "Could not determine label type from definition {dfName}"
  let .inductInfo indVal ← getConstInfo labelTypeName
    | throwError "Could not retrieve inductive info for {labelTypeName}"
  -- Allow empty inductives (zero constructors); for non-empty ones, check enum-ness
  unless indVal.ctors.isEmpty || (← isEnumType labelTypeName) do
    throwError "Label type {labelTypeName} is not an enum type"
  let results ← do
    indVal.ctors.mapM fun ctor => do
      lambdaBoundedTelescope dfExpr (argsSize - 1) fun _ body => do
        -- Exploit the fact that label types don't have universe parameters
        let ctorExpr := Lean.mkConst ctor
        let app := mkApp body ctorExpr
        let result ← whnf app
        pure <| Bool.not <| hasNoneInstance result
  pure (labelTypeName, results.toArray)
where hasNoneInstance (e : Expr) : Bool :=
  Option.isSome <| e.find? fun subExpr => subExpr.isConstOf ``instOptionalTCNone

meta def genAllSomePredicateSyntax (dfName : Name) : MetaM (TSyntax ``Parser.Term.bracketedBinder × Term) := do
  let (labelTypeName, results) ← genAllSomePredicateCore dfName
  let casesOn := labelTypeName ++ `casesOn
  let quotedResults : Array Term := results.map quote
  let l ← Lean.mkIdent <$> mkFreshBinderName
  let binder ← `(bracketedBinder| ($l : $(mkIdent labelTypeName)))
  let body ← `($(mkIdent casesOn) $l $quotedResults*)
  pure (binder, body)

meta def genAllSomePredicateTermElab (dfName : Name) : TermElabM Expr := do
  let (labelTypeName, results) ← genAllSomePredicateCore dfName
  let casesOn := labelTypeName ++ `casesOn
  let l ← mkFreshUserName `l
  withLocalDeclD l (mkConst labelTypeName) fun lIdent => do
    let motive ← mkLambdaFVars #[lIdent] (mkConst ``Bool)
    let body ← mkAppOptM casesOn (#[motive, lIdent] ++ results.map (toExpr ·) |>.map Option.some)
    mkLambdaFVars #[lIdent] body

-- def genAllSomePredicateDefSyntax (dfName : Name) (outputName : Name) : MetaM Command := do
--   let (binder, body) ← genAllSomePredicateSyntax dfName
--   `(def $(mkIdent outputName) $binder:bracketedBinder : $(mkIdent ``Bool) := $body:term)

-- def genAllSomePredicateCmd (dfName : Name) (outputName : Name) : CommandElabM Unit := do
--   let cmd ← liftTermElabM <| genAllSomePredicateDefSyntax dfName outputName
--   elabVeilCommand cmd

meta def genAllSomePredicateCmd [Monad m] [MonadQuotation m] [MonadExceptOf Exception m] [AddErrorMessageContext m] (dfName : Name) (outputName : Name) : m Syntax := do
  let checkTerm := Syntax.mkApp (mkIdent ``OptionalTC.genAllSomePredicateTermElab) #[quote dfName]
  `(def $(mkIdent outputName) := by_elab $checkTerm:term)

end OptionalTC

end OptionalTypeclassInstance

end Veil
