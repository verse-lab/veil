module

public import Batteries.Data.List.Basic
public import Lace.Util.IteratedProd

@[expose] public section

namespace Veil

/-- An iterated function type. This is explicitly recursive and reducible so
low-transparency elaboration can expose its arrow structure without unfolding
`List.foldr`. -/
@[reducible] def IteratedArrow (codomain : Type) : List Type → Type
  | [] => codomain
  | t :: ts => t → IteratedArrow codomain ts

end Veil

namespace Lace

section IteratedProd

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

-- NOTE: this should have some effect like deforestation, compared to using
-- `cartesianProduct` directly
-- TODO this might be too ... specific? or for monad?
def IteratedProd.foldMap {α : Type} {ts : List Type}
  (init : α) (f : Veil.IteratedArrow (α → α) ts)
  (elements : IteratedProd <| ts.map (Unit → List ·)) : α :=
  match ts, elements with
  | [], _ => f init
  | _ :: _, (lis, elements) =>
    let liss := lis ()
    liss.foldl (init := init) fun a b =>
      IteratedProd.foldMap a (f b) elements

def IteratedProd.allComplete {ts : List Type}
    (elements : IteratedProd (ts.map (Unit → List ·))) : Prop :=
  elements.fold True (fun lis acc => (∀ a, a ∈ lis ()) ∧ acc)

end IteratedProd

end Lace
