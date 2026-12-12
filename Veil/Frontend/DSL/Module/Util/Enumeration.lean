module

public import Veil.Frontend.DSL.Module.EnumLemmas
public meta import Veil.Frontend.DSL.Module.Util.Basic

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

/-- Register each enum value as a trigger for its class's `distinct` axiom and generate the
two quantifier expansions for explicit use with `simp only`. -/
def mkEnumProofCommands (id : Ident) (elems : Array Ident) :
    CommandElabM (Array (TSyntax `command)) := do
  let cls := Ident.toEnumClass id
  let field := fun (n : Name) => Lean.mkIdent (cls.getId ++ n)
  let vals := elems.map fun el => field el.getId
  let distinctAx := field enumDistinctName
  let completeAx := field enumCompleteName
  let patterns ← vals.mapM fun v => `(command| grind_pattern $distinctAx => ($v : $id))
  let pred := Lean.mkIdent `P
  let props ← vals.mapM fun v => `($pred $v)
  -- A user may have named an enum value `forall_T` or `exists_T`.
  let lemmaName (pfx : String) := liftMacroM do
    return Lean.mkIdent (← mkUnusedBaseName (cls.getId ++ id.getId.appendBefore pfx))
  let forallName ← lemmaName "forall_"
  let existsName ← lemmaName "exists_"
  -- Each proof contains the list of values once. The complete axiom and the expanded
  -- conclusion match the list-based theorem by definitional equality.
  let forallLemma ← `(command| theorem $forallName {$id : Type} [$cls $id] {$pred : $id → Prop} :
    (∀ x, $pred x) ↔ $(← repeatedAnd props) :=
      Enum.forall_of_complete [$[$vals],*] $completeAx $pred)
  let existsLemma ← `(command| theorem $existsName {$id : Type} [$cls $id] {$pred : $id → Prop} :
    (∃ x, $pred x) ↔ $(← repeatedOr props) :=
      Enum.exists_of_complete [$[$vals],*] $completeAx $pred)
  return patterns ++ #[forallLemma, existsLemma]

/-- Generate a concrete inductive type and instances for an enum-like type.
    Used for both user-defined enums and generated ActionTag types. -/
def mkEnumConcreteType {m} [Monad m] [MonadQuotation m] (id : Ident) (elems : Array Ident) : m (Array (TSyntax `command)) := do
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
  let distinctField ← `(Lean.Parser.Term.structInstField| $enumDistinct:ident :=  (by (try decide); (try grind)))
  let completeField ← do
    let x := mkVeilImplementationDetailIdent `x
    `(Lean.Parser.Term.structInstField| $enumComplete:ident := (by intro $x:ident <;> cases $x:ident <;> (first | decide | grind)))
  let fields := instFields ++ #[distinctField, completeField]
  let instanceAx ← `(command|scoped instance : $(Ident.toEnumClass id) $name where $[$fields]*)
  -- derive instances for the concrete type
  let derivedInsts ← do
    let insts := #[``Hashable, ``Enumeration, ``FinEncodable].map Lean.mkIdent
    `(command| deriving instance $[$insts:ident],* for $name)
  let ordInst ← `(command| instance : $(mkIdent ``Ord) $name := $(mkIdent ``Veil.Ord.ofFinEncodable) $name)
  let transOrdInst ← `(command| instance : $(mkIdent ``Std.TransOrd) $name := $(mkIdent ``Veil.Std.TransOrd.ofFinEncodable) $name)
  let lawfulEqOrdInst ← `(command| instance : $(mkIdent ``Std.LawfulEqOrd) $name := $(mkIdent ``Veil.Std.LawfulEqOrd.ofFinEncodable) $name)
  return #[indType, reprInst, toJsonInst, instanceAx, derivedInsts, ordInst, transOrdInst, lawfulEqOrdInst]

end Veil
