module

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

/-- Resolve the enum after its declaration has been elaborated. Its actual
name includes a private prefix in non-public Lean module sections. -/
elab "veil_enum_nodup% " enumId:Lean.Parser.ident : term => do
  let owner ← resolveGlobalConstNoOverload enumId
  return mkConst (generatedName `Enumeration owner `enumList_nodup)

/-- The concrete tag of a wide module is its declaration-order index. The finite
type rules out unused indices and keeps every named tag available to Lean clients.
SMT queries use its natural-number value, constrained by the action disjunct. -/
def mkIndexedActionTags (elems : Array Ident) : CommandElabM (Array Command) := do
  let name := Ident.toEnumConcreteType actionTagType
  -- Keep the bound as a module-specific definition. Instance search can then
  -- distinguish its tags from ordinary Fin values and from other modules of
  -- the same size, while all Fin operations still use the original index.
  let count := mkVeilImplementationDetailIdent `actionTagCount
  let names := mkVeilImplementationDetailIdent `actionTagNames
  let countDecl ← `(command| def $count : Nat := $(Syntax.mkNatLit elems.size))
  let nonzero ← `(command| instance : NeZero $count := ⟨by decide⟩)
  let typeDecl ← `(command| abbrev $name := Fin $count)
  let strings := elems.map fun el => Syntax.mkStrLit el.getId.eraseMacroScopes.getString!
  -- The kernel can check a long array's size past the elaborator's recursion limit.
  let table ← `(command| def $names : Vector String $count := ⟨#[$[$strings],*], by decide +kernel⟩)
  let reprInst ← `(command| instance : Repr $name where
    reprPrec tag _ := Std.Format.text (Vector.get $names tag))
  let jsonInst ← `(command| instance : Lean.ToJson $name where
    toJson tag := Lean.Json.str (Vector.get $names tag))
  let tags ← elems.mapIdxM fun i el => do
    let tag := Lean.mkIdent (name.getId ++ el.getId)
    `(command| @[match_pattern] abbrev $tag : $name := ⟨$(Syntax.mkNatLit i), by decide⟩)
  return #[countDecl, nonzero, typeDecl, table, reprInst, jsonInst] ++ tags

/-- Generate a concrete inductive type and instances for an enum-like type.
    Used for both user-defined enums and generated ActionTag types. -/
def mkEnumConcreteType {m} [Monad m] [MonadQuotation m] [MonadResolveName m] (id : Ident) (elems : Array Ident) : m (Array (TSyntax `command)) := do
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
  -- derive instances for the concrete type
  let derivedInsts ← do
    let insts := #[``Hashable, ``Enumeration, ``FinEncodable].map Lean.mkIdent
    `(command| deriving instance $[$insts:ident],* for $name)
  -- show that the concrete type satisfies the axiomatisation
  let concElems : Array Ident := elems.map fun el => Lean.mkIdent (name.getId ++ el.getId)
  let instFields ← (elems.zip concElems).mapM fun (el, concEl) => `(Lean.Parser.Term.structInstField| $el:ident := $concEl:ident)
  -- Enumeration already proved that the constructor list is complete and has no duplicates.
  let distinctProof ← if elems.isEmpty then `(term| by decide) else do
    `(term| by exact ($(mkCIdent `distinctN_pairwise_neq) _).2 (veil_enum_nodup% $name))
  let distinctField ← `(Lean.Parser.Term.structInstField| $enumDistinct:ident := $distinctProof)
  let completeField ← do
    let x := mkVeilImplementationDetailIdent `x
    `(Lean.Parser.Term.structInstField| $enumComplete:ident := (by
      intro $x:ident
      have h : $x ∈ [$[$concElems],*] := Enumeration.complete $x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      all_goals exact h))
  let fields := instFields ++ #[distinctField, completeField]
  let instanceAx ← `(command|scoped instance : $(Ident.toEnumClass id) $name where $[$fields]*)
  let ordInst ← `(command| instance : $(mkIdent ``Ord) $name := $(mkIdent ``Veil.Ord.ofFinEncodable) $name)
  let transOrdInst ← `(command| instance : $(mkIdent ``Std.TransOrd) $name := $(mkIdent ``Veil.Std.TransOrd.ofFinEncodable) $name)
  let lawfulEqOrdInst ← `(command| instance : $(mkIdent ``Std.LawfulEqOrd) $name := $(mkIdent ``Veil.Std.LawfulEqOrd.ofFinEncodable) $name)
  return #[indType, reprInst, toJsonInst, derivedInsts, instanceAx, ordInst, transOrdInst, lawfulEqOrdInst]

end Veil
