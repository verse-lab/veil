module

public meta import Lean
public meta import Lentil.Basic
public meta import Veil.Util.Meta

public meta section
open Lean Parser

namespace Veil

/-! # Module representation

  This file contains the in-memory representation of Veil DSL modules.

-/

/-! ## Metadata -/

inductive ModuleTypeClassKind where
  /-- We put every (not user-defined) assumption about the sorts into this
  kind. -/
  | sortAssumption
  /-- This typeclass assumption relates to the background theory.
  `IsSubReaderOf` goes here. -/
  | backgroundTheory
  /-- This typeclass assumption relates to the state of the environment that
  this module operates in. `IsSubStateOf` goes here. -/
  | environmentState
  /-- `∀ f, FieldRepresentation (State.Label.toDomain f) (State.Label.toCodomain f) (χ f)` -/
  | fieldRepresentation
  /-- `∀ f, LawfulFieldRepresentation (State.Label.toDomain f) (State.Label.toCodomain f) (χ f) (χ_rep f)` -/
  | lawfulFieldRepresentation
  /-- This typeclass assumption was made explicitly by the user via
  `instantiate`. -/
  | userDefined
deriving Inhabited, BEq, Repr

inductive DefinitionParameterKind where
  /-- An explicit parameter, e.g. `(n : node)` -/
  | explicit
  /-- An implicit parameter, e.g. `{m : Mode}` -/
  | implicit
  /-- A typeclass parameter, e.g. `[Decidable P]` -/
  | typeclass
deriving Inhabited, BEq, Repr

/-- The kind of a (FOL) sort parameter. Sorts can be either uninterpreted
(declared via `type`) or enum (declared via `enum`). -/
inductive SortKind where
  | uninterpretedSort
  | enumSort
deriving Inhabited, BEq, Hashable, Repr

/-- Veil definitions can have parameters, and there are many kinds of
parameters. All of these (except `definitionParameter`) are, in some sense,
parameters of the module (i.e. parameters that all definitions in the module
inherit). -/
inductive ParameterKind where
  /-- For `.do` definitions of actions, this is the mode parameter. -/
  | mode
  /-- A (FOL) sort, i.e. a Lean type. The `sort` parameters are those that
  are used to declare the `State` type of the module. -/
  | sort (kind : SortKind)
  /-- A user-declared parameter of arbitrary type (e.g., `param n : Nat`).
  These flow through the system like sorts (parameterizing `State`, `Theory`, `Label`,
  etc.) but do not trigger sort-specific behaviors like auto-generated
  `DecidableEq`/`Inhabited` instances. -/
  | userParameter
  /-- The type of the state of the _environment_ that this module
  operates in. The module's own state will be a sub-state of this. -/
  | environmentState -- i.e. `σ`
  /-- The background theory of the environment that this module
  operates in. The module's own background theory will be a sub-reader
  of this. -/
  | backgroundTheory -- i.e. `ρ`
  /-- The `χ : State.Label → Type` parameter. It defines the concrete type of
  the state components. -/
  | fieldConcreteType -- i.e. `χ`
  /-- A typeclass assumption this module makes -/
  | moduleTypeclass (kind : ModuleTypeClassKind)
  /-- A parameter that _a particular definition_ makes. -/
  | definitionParameter (defName : Name) (kind : DefinitionParameterKind)
  /-- The auto-generated theory value parameter appended to state predicates. -/
  | theoryArg
  /-- The auto-generated state value parameter appended to state predicates. -/
  | stateArg
deriving Inhabited, BEq, Repr

inductive Mutability where
  /-- This should go in the `mutable` state. -/
  | mutable
  /-- This should go in the `immutable` background theory. -/
  | immutable
  /-- Mutability is inherited from the child module. This is only
  allowed for `module` state components. -/
  | inherit
deriving Inhabited, BEq, Hashable, Repr

inductive StateComponentKind where
  /-- A first-order constant -/
  | individual
  /-- A first-order relation -/
  | relation
  /-- A first-order function -/
  | function
  /-- A structure that represents the state of a child module. This
  will lift the immutable (background theory of the child) into the
  parent, and the mutable state of the child into the parent. If
  multiple children of the same `Module` type exist, only one instance
  of the background theory will be lifted. -/
  | module
deriving Inhabited, BEq, Hashable, Repr

/-- How is the type (i.e. Lean type) of the state component given? -/
inductive StateComponentType where
  /-- e.g. `stateComponentName : Int -> vertex -> Prop` -/
  | simple (t : TSyntax ``Command.structSimpleBinder)
  /-- e.g. `(r : Int) (v : vertex)` and `Prop` -/
  | complex (binders : TSyntaxArray ``Term.bracketedBinder) (dom : Term)
deriving Inhabited, BEq

inductive ProcedureInfo
  /-- A procedure that is called by the environment to initialize the module. -/
  | initializer
  /-- Callable by the environment -/
  | action (name : Name) (definedViaTransition : Bool := false)
  /-- Not callable by the environment -/
  | procedure (name : Name)
deriving Inhabited, BEq, Hashable, Repr

inductive StateAssertionKind
  /-- A property of the immutable background theory. -/
  | assumption
  /-- A property of the mutable state. -/
  | invariant
  /-- Mean the same thing as `invariant`, but `safety` is as a convention
  used to denote the main, top-level properties of the system, whereas
  `invariant` clauses support the safety properties.-/
  | safety
  /-- An `trusted invariant` is different from an `assumption` in that
  it can refer to `mutable` state. It differs from an `invariant` in
  that is only assumed, not checked. -/
  | trustedInvariant
  | termination
  /-- A `state_constraint` filters out states during model checking.
  States that do not satisfy the constraint are not explored. -/
  | stateConstraint
deriving BEq, Hashable, Repr

instance : Inhabited StateAssertionKind where
  default := StateAssertionKind.invariant

inductive DerivedDefinitionKind where
  /-- This derived definition is like the `State` type, in terms of the
  parameters it needs. -/
  | stateLike
  /-- This derived definition is like an `assumption`, in terms of the
  parameters it needs. -/
  | assumptionLike
  /-- This derived definition is like an `invariant`, in terms of the
  parameters it needs. -/
  | invariantLike
  /-- This derived definition is like an `action`, in terms of the
  parameters it needs. -/
  | actionLike
  /-- This derived definition is like a `.do` definition of an action, in terms
  of the parameters it needs. This means the same base parameters as if
  definition was `actionLike`, but the first parameter is the mode parameter.-/
  | actionDoLike
  /-- This derived definition is like a `theorem` in terms of the
  parameters it needs. -/
  | theoremLike
  /-- This is a ghost definition over background theory and state.
  When `isRelation` is true, it is a ghost relation (a predicate returning `Prop`). -/
  | ghost (isRelation : Bool)
  /-- This is a ghost definition over background theory only.
  When `isRelation` is true, it is a ghost relation (a predicate returning `Prop`). -/
  | theoryGhost (isRelation : Bool)
  /-- This is a temporal formula over the background theory, declared with `veil_temporal_def`.
  It takes the same parameters as an action. -/
  | temporal
deriving Inhabited, BEq, Hashable, Repr

inductive DeclarationKind where
  /-- Don't include `extraParams` here! -/
  | moduleParameter
  | stateComponent (m : Mutability) (k : StateComponentKind)
  | stateAssertion (k : StateAssertionKind)
  | procedure (info : ProcedureInfo)
  | derivedDefinition (k : DerivedDefinitionKind) (derivedFrom : Std.HashSet Name)
  | temporalProperty
deriving Inhabited

instance : BEq DeclarationKind where
  beq a b :=
    match a, b with
    | .moduleParameter, .moduleParameter => true
    | .stateComponent a b, .stateComponent c d => a == c && b == d
    | .stateAssertion a, .stateAssertion b => a == b
    | .procedure a, .procedure b => a == b
    | .derivedDefinition a b, .derivedDefinition c d => a == c && b.all (fun x => d.contains x) && d.all (fun x => b.contains x)
    | .temporalProperty, .temporalProperty => true
    | _, _ => false

instance : Repr DeclarationKind where
  reprPrec a _ :=
    match a with
    | .moduleParameter => "moduleParameter"
    | .stateComponent a b => s!"stateComponent {repr a} {repr b}"
    | .stateAssertion a => s!"stateAssertion {repr a}"
    | .procedure a => s!"procedure {repr a}"
    | .derivedDefinition a b => s!"derivedDefinition {repr a} (derivedFrom: {repr b.toArray})"
    | .temporalProperty => "temporalProperty"

/-! ## Actual representations -/

inductive ParameterDefault where
  | term (term : Term)
  | tactic (tactic : TSyntax ``Tactic.tacticSeq)
deriving Inhabited, BEq, Repr

structure Parameter where
  kind : ParameterKind
  name : Name
  type : Term
  default : Option ParameterDefault := .none
  /-- The user-written syntax that resulted in the declaration of this
  parameter. Note that multiple parameters might be due to the same
  user-provided syntax. -/
  userSyntax : Syntax
deriving Inhabited, BEq

/-- Context-independent identity of a generated typeclass parameter (an
"extra param"): the closed value of its minted `_veil_dec_type` abbrev plus
the names of the binders the parameter's `type` syntax applies it to. This
identifies the instance across elaboration contexts without re-elaboration.
Not stored on parameters; recovered by `Parameter.extraParamKey?`. -/
structure ExtraParamKey where
  /-- Value of the minted abbrev (fvar-free), universe params renamed
  canonically. -/
  closedType : Expr
  /-- Names of the binders the abbrev is applied to. -/
  args : Array Name
deriving Inhabited, BEq, Hashable

/-- Module-wide registry giving definitionally equal extra params one
canonical name and type across declarations; see
`Module.canonicalizeExtraParams`. -/
abbrev ExtraParamRegistry := CanonicalRegistry Parameter ExtraParamKey

structure StateComponent where
  /-- Is this state component mutable or immutable? -/
  mutability : Mutability
  /-- Is this an `individual`, a `relation`, or ` function`?-/
  kind          : StateComponentKind
  /-- The name of the state component -/
  name          : Name
  /-- The Lean syntax that declares the type of this state component -/
  type          : StateComponentType
  /-- The terms for the domain of the field. -/
  domainTerms   : Array Term
  /-- The term for the codomain of the field. -/
  codomainTerm  : Term
  /-- The user-written syntax that resulted in the declaration of this
  state component. -/
  userSyntax    : Syntax
deriving Inhabited, BEq

def StateComponent.declarationKind (sc : StateComponent) : DeclarationKind := .stateComponent sc.mutability sc.kind

/-- Get the list syntax for the domain terms of a field. -/
def StateComponent.domainList [Monad m] [MonadQuotation m] (sc : StateComponent) : m Term := `([ $[$sc.domainTerms],* ])

structure StateAssertion where
  kind : StateAssertionKind
  name : Name
  /-- "Extra parameters" that are needed to make this assertion
  decidable/checkable. -/
  extraParams : Array Parameter
  /-- Lean term for this predicate -/
  term : Term
  /-- The sets of assertions that this assertion is in. -/
  inSets : Std.HashSet Name
  /-- The user-written syntax that resulted in the declaration of this
  assertion. -/
  userSyntax : Syntax
deriving Inhabited

def StateAssertion.declarationKind (sa : StateAssertion) : DeclarationKind := .stateAssertion sa.kind


/-- Which of `prove_temporal_by` and `#temporal_check` a temporal property is for. -/
inductive TemporalTarget where
  /-- Both proved and model checked. -/
  | both
  /-- Only proved, through its shallow definition (a `Lentil.pred`). -/
  | verify
  /-- Only model checked, through its deep definition (an `Lasso.Formula` syntax tree). -/
  | check
deriving Inhabited, BEq, Repr

/-- Whether this target includes model checking, i.e. the deep definition `p.ast`. -/
def TemporalTarget.needsCheck : TemporalTarget → Bool
  | .verify => false
  | _ => true

/-- Whether this target includes proving, i.e. the shallow definition `p`. -/
def TemporalTarget.needsVerify : TemporalTarget → Bool
  | .check => false
  | _ => true

/-- A temporal property is a temporal formula over the system's execution traces. Its shallow definition
`p`, a `Lentil.pred`, is what `prove_temporal_by` proves, and its deep definition `p.ast`, an
`Lasso.Formula` syntax tree, is what `#temporal_check` checks. -/
structure TemporalProperty where
  name : Name
  /-- The formula as written. The shallow definition elaborates it through Lentil's `[tlfml| …]`,
  the deep one through `[ltl| …]`. -/
  formula : TSyntax `tlfml
  /-- Whether the property is proved, model checked, or both. A definition that fails to elaborate is
  dropped from `.both` (see `Module.dropTemporalDefinition`). -/
  target : TemporalTarget := .both
  /-- Whether the deep definition is yet to be generated. -/
  checkPending : Bool := false
  /-- Whether the shallow definition is yet to be generated. -/
  verifyPending : Bool := false
  /-- Extra parameters needed to elaborate the shallow definition. -/
  extraParams : Array Parameter := #[]
  /-- The user-written syntax -/
  userSyntax : Syntax
deriving Inhabited

/--
  A `procedure` is a chunk of imperative code that takes arguments and
  potentially returns a value.

  If you think in terms of transition systems, an `action` is a
  procedure that behaves as a visible `transition` of the system,
  whereas a regular `procedure` is an internal, invisible transition.

  | Veil        | Ivy equivalent  |
  |-------------|-----------------|
  | `procedure` | `action`        |
  | `action`    | `export action` |
 -/

abbrev ActionSyntax := TSyntax ``Term.doSeq

structure ProcedureSpecification where
  /-- Is this an `action` or a `procedure`? And what is its declaration? -/
  info : ProcedureInfo
  /-- Parameters of the current action, i.e. the arguments the action
  _actually_ takes, e.g. `(n:node)`. -/
  params : Array Parameter
  /-- "Extra parameters" that are needed to make this action
  executable. -/
  extraParams : Array Parameter
  /-- DSL expression for the specification of this action -/
  spec : Option ActionSyntax
  /-- DSL expression for this action -/
  code : ActionSyntax
  /-- The user-written syntax that resulted in the declaration of this
  procedure. -/
  userSyntax : Syntax
deriving Inhabited, BEq

def ProcedureInfo.declarationKind (pi : ProcedureInfo) : DeclarationKind := .procedure pi
def ProcedureSpecification.declarationKind (ps : ProcedureSpecification) : DeclarationKind := ps.info.declarationKind

/-- Modules can depend on other modules, which must be
fully-instantiated with arguments provided for all the module
parameters. -/
structure ModuleDependency where
  /-- The name of the module that this module depends on. This is used
  to lookup the module in the global environment. -/
  name : Name
  /-- Modules can be referred to in the dependee by an alias. This
  allows multiple instantiations of child/depended on modules in a
  parent. -/
  «alias» : Option Name
  /-- Instantiations of the module's parameters, i.e. the arguments
  passed to the module when it is instantiated. -/
  arguments : Array Term
  /-- The user-written syntax that resulted in the declaration of this
  module dependency. -/
  userSyntax : Syntax
deriving Inhabited, BEq

/-- A derived definition is not directly part of the module, but
programmatically generated/derived from some of the module's
definitions. Examples of this are `Invariants` and `Assumptions`. -/
structure DerivedDefinition where
  /-- The name of this definition in the Lean environment. -/
  name : Name
  /-- The kind of this derived definition. -/
  kind : DerivedDefinitionKind
  /-- Params that this derived definition actually takes. This
  corresponds to the `params` field of `ProcedureSpecification`, and is
  used for `actionLike` derived definitions. -/
  params : Array Parameter
  /-- Extra parameters this definition needs. -/
  extraParams : Array Parameter
  /-- The definitions that this derived definition depends on. -/
  derivedFrom : Std.HashSet Name
  /-- The syntax of the definition that was derived. -/
  stx : Option Command
deriving Inhabited

def DerivedDefinition.declarationKind (dd : DerivedDefinition) : DeclarationKind := .derivedDefinition dd.kind dd.derivedFrom

/-- One module parameter fixed by `prove_on_instantiation`. -/
structure ProofInstantiationEntry where
  /-- The parameter's name. -/
  name : Name
  /-- The syntax put in place of the parameter: the user's term for a type or
  `param`, or the generated constant applied to the parameters it uses for an
  instance. It mentions only parameters that stay. -/
  replacement : Term
  /-- The user-named parameters whose instantiation fixed this one. The entry
  is shown to SMT exactly when all of them are. -/
  roots : Array Name
deriving Inhabited, BEq

/-- What `prove_on_instantiation` set: the verification conditions are stated
on the instantiated system, and the SMT path proves them on the module with
only the parameters in `smtSees` instantiated. -/
structure ProofInstantiation where
  /-- Fixed parameters, in parameter order. -/
  entries : Array ProofInstantiationEntry
  /-- User-named parameters whose instantiation SMT sees, by default. -/
  smtSees : Array Name := #[]
  /-- Per-VC override of `smtSees`, keyed by (action, property). -/
  smtSeesFor : Array ((Name × Name) × Array Name) := #[]
deriving Inhabited, BEq

def ProofInstantiation.find? (pi : ProofInstantiation) (n : Name) : Option ProofInstantiationEntry :=
  pi.entries.find? (·.name == n)

/-- The user-named parameters SMT sees for the VC of `act` and `property`. -/
def ProofInstantiation.seesFor (pi : ProofInstantiation) (act property : Name) : Array Name :=
  match pi.smtSeesFor.find? (·.1 == (act, property)) with
  | some (_, sees) => sees
  | none => pi.smtSees

/-- The entries SMT sees when it sees the user-named parameters `sees`. -/
def ProofInstantiation.seenEntries (pi : ProofInstantiation) (sees : Array Name) :
    Array ProofInstantiationEntry :=
  pi.entries.filter fun e => e.roots.all sees.contains

structure Module where
  /-- The name of the module -/
  name : Name
  /-- The parameters of the module -/
  parameters : Array Parameter
  /-- Modules that this module depends on (i.e. instantiates) -/
  dependencies : Array ModuleDependency
  /-- All constants, relations, and functions that compose the state.
  This basically defines a FOL signature. -/
  signature : Array StateComponent
  /-- Procedures of the system, some of which are marked as `action`s,
  i.e. procedures that can be called by the environment. One of these
  must be the `initializer` procedure. (A module can have only one
  initializer.) -/
  procedures : Array ProcedureSpecification
  /-- The assertions that this module makes -/
  assertions : Array StateAssertion
  /-- Temporal properties declared in this module, to be proved, model checked, or both. -/
  temporalProperties : Array TemporalProperty

  /-- Derived definitions that this module has. -/
  protected _derivedDefinitions : Std.HashMap Name DerivedDefinition

  /-- Implementation detail. Used to check that names are unique. -/
  protected _declarations : Std.HashMap Name DeclarationKind

  /-- Implementation detail. Whether the state (and background theory)
  of this module has been defined as a Lean `structure` definition.
  This is done explicitly by `#gen_state`, or implicitly when a
  `procedure`/`action` or assertion is defined. -/
  protected _stateDefined : Bool := false

  /-- Implementation detail. Stores the syntax of the command that finalized
  the specification (the set of `procedures` and `assertions` was fixed).
  This is done explicitly when `#gen_spec` is executed, or implicitly when
  `#check_invariants` or `#model_check` is invoked. Derived definitions
  can still be added after this. -/
  protected _specFinalizedAt : Option Syntax := none

  /-- Implementation detail. Set when `#gen_spec` runs with
  `veil.deferVCGeneration`: the verification conditions, and the definitions
  they need, are then generated by the first verification command, which
  clears this. -/
  protected _vcGenerationDeferred : Bool := false

  /-- Assertions can be grouped into "sets", which are checked
  independently of each other. Sets are per-module. By default, all
  assertions are added to the same set. -/
  protected _assertionSets : Std.HashMap Name (Std.HashSet Name) := Std.HashMap.emptyWithCapacity

  protected _useLocalRPropTC : Bool := true

  /-- Per-module configuration of which concrete types to use for fields.
  Key is the field kind (`relation` or `function`), value is the type name. -/
  protected _concreteRepConfig : Std.HashMap StateComponentKind Name := Std.HashMap.emptyWithCapacity

  /-- Gives def-eq generated typeclass parameters ("extra params") one
  canonical name and type across declarations. See
  `Module.canonicalizeExtraParams`. -/
  protected _extraParamRegistry : ExtraParamRegistry := {}

  /-- Set by `prove_on_instantiation`: the verification conditions are stated
  on this instantiation of the module's parameters. -/
  protected _proofInstantiation : Option ProofInstantiation := none
deriving Inhabited

def Module.defaultAssertionSet (mod : Module) : Name := mod.name

end Veil
