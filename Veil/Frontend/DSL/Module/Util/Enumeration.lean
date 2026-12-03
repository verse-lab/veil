module

public import Smt.Reconstruct.Prop.Core
public meta import Veil.Frontend.DSL.Module.Util.Basic
public meta import Veil.Util.GeneratedNames

namespace Veil

/-- Turn membership in a constructor list into the enum's completeness disjunction. -/
public theorem enumCompleteOfMem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    orN (xs.map (x = ·)) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    cases ys with
    | nil => simpa [orN] using h
    | cons z zs => exact (List.mem_cons.mp h).imp id ih

end Veil

public meta section

open Lean Parser Elab Command Term Meta Tactic

namespace Veil

/-! ## Enum-like Type Generation Helpers -/

/-- Generate a disjunction of equality constraints: `x = a ∨ x = b ∨ ...` -/
private def isEqualToOneOf {m} [Monad m] [MonadQuotation m] (x : TSyntax `term) (xs : Array (TSyntax `term)) : m (TSyntax `term) := do
  let equalities ← xs.mapM (fun elem => `($x = $(elem)))
  repeatedOr equalities

/-- Generate an axiomatisation class for an enum-like type with distinctness and completeness axioms.
    Used for both user-defined enums and generated ActionTag types. -/
def mkEnumAxiomatisation {m} [Monad m] [MonadQuotation m]
    (id : Ident) (elems : Array Ident) : m (Ident × TSyntax `command) := do
  let variants ← elems.mapM (fun elem => `(Command.structSimpleBinder|$elem:ident : $id))
  let (class_name, ax_distinct, ax_complete) := (Ident.toEnumClass id, enumDistinct, enumComplete)
  let ax_distinct ←
    `(Command.structSimpleBinder|$ax_distinct:ident : $(mkCIdent `distinctN):ident [$[$elems],*])
  let x := mkVeilImplementationDetailIdent `x
  let ax_complete ← `(Command.structSimpleBinder|$ax_complete:ident : ∀ ($x : $id), $(← isEqualToOneOf x elems))
  let class_decl ← `(
    class $class_name ($id : $(mkIdent ``outParam) Type) where
      $[$variants]*
      $ax_distinct
      $ax_complete)
  return (class_name, class_decl)

/-- Generate a concrete inductive type and instances for an enum-like type.
    Used for both user-defined enums and generated ActionTag types. -/
def mkEnumConcreteType {m} [Monad m] [MonadQuotation m] [MonadResolveName m]
    (id : Ident) (elems : Array Ident) : m (Array (TSyntax `command)) := do
  let name := Ident.toEnumConcreteType id
  let ctors ← elems.mapM fun el => `(Lean.Parser.Command.ctor| | $el:ident )
  let baseClasses := #[``DecidableEq].map Lean.mkIdent
  let derivings := if !ctors.isEmpty then baseClasses ++ (#[ ``Inhabited, ``Nonempty].map Lean.mkIdent) else baseClasses
  let indType ← `(inductive $name where $[$ctors]* deriving $[$derivings:ident],*)
  -- The bare name of each element, as `@[veil_decl]` types show their constructors.
  let reprInst ← `(command| deriving instance $(Lean.mkIdent ``ConstructorRepr):ident for $name)
  let toJsonInst ← `(command|
    instance : $(Lean.mkIdent ``Lean.ToJson) $name where
      $(Lean.mkIdent `toJson):ident x := $(Lean.mkIdent ``Lean.Json.str) ($(Lean.mkIdent ``reprStr) x))
  -- show that the concrete type satisfies the axiomatisation
  let concElems : Array Ident := elems.map fun el => Lean.mkIdent (name.getId ++ el.getId)
  let instFields ← (elems.zip concElems).mapM fun (el, concEl) => `(Lean.Parser.Term.structInstField| $el:ident := $concEl:ident)
  -- The Enumeration deriving handler has already proved that the constructor list has no duplicates.
  let distinctField ← if elems.isEmpty then
      `(Lean.Parser.Term.structInstField| $enumDistinct:ident := by decide)
    else do
      let enumName := (← getCurrNamespace) ++ name.getId
      let nodup := mkCIdent (generatedName `Enumeration enumName `enumList_nodup)
      `(Lean.Parser.Term.structInstField| $enumDistinct:ident := by
          exact ($(mkCIdent ``distinctN_pairwise_neq) _).2 $nodup)
  let completeField ← do
    let x := mkVeilImplementationDetailIdent `x
    if elems.isEmpty then
      `(Lean.Parser.Term.structInstField| $enumComplete:ident := by intro $x:ident; cases $x:ident)
    else
      `(Lean.Parser.Term.structInstField| $enumComplete:ident := by
          intro $x:ident
          exact $(mkCIdent ``enumCompleteOfMem) ($(mkCIdent ``Enumeration.complete) $x))
  let fields := instFields ++ #[distinctField, completeField]
  let instanceAx ← `(command|scoped instance : $(Ident.toEnumClass id) $name where $[$fields]*)
  -- derive instances for the concrete type
  let derivedInsts ← do
    let insts := #[``Hashable, ``Enumeration, ``FinEncodable].map Lean.mkIdent
    `(command| deriving instance $[$insts:ident],* for $name)
  let ordInst ← `(command| instance : $(mkIdent ``Ord) $name := $(mkIdent ``Veil.Ord.ofFinEncodable) $name)
  let transOrdInst ← `(command| instance : $(mkIdent ``Std.TransOrd) $name := $(mkIdent ``Veil.Std.TransOrd.ofFinEncodable) $name)
  let lawfulEqOrdInst ← `(command| instance : $(mkIdent ``Std.LawfulEqOrd) $name := $(mkIdent ``Veil.Std.LawfulEqOrd.ofFinEncodable) $name)
  return #[indType, reprInst, toJsonInst, derivedInsts, instanceAx, ordInst, transOrdInst, lawfulEqOrdInst]

end Veil
