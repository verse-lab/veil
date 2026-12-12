module

public meta import Lean
public meta import Veil.Frontend.DSL.Module.Representation
public meta import Veil.Frontend.DSL.Module.Util
public meta import Veil.Frontend.DSL.Infra.EnvExtensions
public meta import Veil.Frontend.DSL.Infra.Metadata
public meta import Veil.Core.Tools.Verifier.Manager

public meta section

/-!
# Proving on an instantiation

`prove_on_instantiation { msgq := List node }` states the module's verification
conditions on the system with some parameters fixed, e.g. a sequence sort fixed
to `List`, while SMT keeps proving them on the module with those parameters
abstract, so that SMT never sees `List`:

* each VC is stated with the fixed parameters replaced (their binders are
  dropped). A hand proof of a VC (`prove_veil_invariant_goal`, `@[veil]`) sees
  the instantiated types and can use their libraries;
* the SMT discharger proves the VC with only the parameters named in
  `smt_sees` replaced, the others universally quantified as before, and applies
  that proof to the fixed values. `smt_sees_for act prop { … }` changes the set
  for one VC.

The proof of a VC on the module with fewer parameters fixed proves it on the
instantiation, so the VCs together show that the invariant is inductive for the
instantiated system.

Efficiency: an instance parameter fixed by the instantiation (given, or inferred
for a fixed type) is elaborated once, when the command runs, into a reducible
constant over the parameters it uses; VCs refer to the constant. A VC's SMT
query is the one Veil makes without the instantiation, except for the
parameters SMT is asked to see, and applying its proof to the fixed values is
checked without unfolding anything.
-/

open Lean Elab Term Meta Command

namespace Veil

/-- Replace each identifier named in `m` by its term, parenthesised. VC syntax
refers to the module's parameters by plain (scope-free) identifiers. The
replacements are parenthesised once, up front. -/
def substParamIdents [Monad m] [MonadQuotation m] (m' : Std.HashMap Name Term) (stx : Syntax) : m Syntax := do
  if m'.isEmpty then return stx
  let mut parens : Std.HashMap Name Syntax := {}
  for (n, t) in m'.toList do
    parens := parens.insert n (← `(($t))).raw
  return go parens stx
where
  go (parens : Std.HashMap Name Syntax) : Syntax → Syntax
    | stx@(.ident _ _ n _) => parens[n]?.getD stx
    | .node info k args => .node info k (args.map (go parens))
    | stx => stx

/-- The substitution replacing the given entries. -/
def ProofInstantiation.substOf (es : Array ProofInstantiationEntry) : Std.HashMap Name Term :=
  es.foldl (init := {}) fun m e => m.insert e.name e.replacement

/-- The parameters of an induction VC, in binder order, if it has them. -/
private def VCMetadata.params? : VCMetadata → Option (Array Parameter)
  | .induction m => some (m.baseParams ++ m.extraParams)
  | .trace _ => none

/-- The (action, property) a VC is about, for `smt_sees_for`. -/
private def VCMetadata.actionProperty? : VCMetadata → Option (Name × Name)
  | .induction m => some (m.action, m.property)
  | .trace _ => none

/-- Split a VC's binders as given by its parameters: `vc.params` holds the
parameters' binders, then any binders the VC builder added after them. -/
private def splitParams (vc : VCData VCMetadata) (ps : Array Parameter) :
    Array (Parameter × TSyntax ``Lean.Parser.Term.bracketedBinder) :=
  ps.zip (vc.params.extract 0 ps.size)

/-- `vc` stated on the instantiation: the fixed parameters' binders dropped and
their identifiers replaced everywhere else. -/
def Module.proofInstantiateVC [Monad m] [MonadQuotation m] (mod : Module) (vc : VCData VCMetadata) :
    m (VCData VCMetadata) := do
  let some pi := mod._proofInstantiation | return vc
  let some ps := vc.metadata.params? | return vc
  let subst := ProofInstantiation.substOf pi.entries
  let kept := (splitParams vc ps).filter (fun (p, _) => (pi.find? p.name).isNone) |>.map (·.2)
  let rest := vc.params.extract ps.size vc.params.size
  return { vc with
    params := ← (kept ++ rest).mapM fun b => return ⟨← substParamIdents subst b.raw⟩
    statement := ⟨← substParamIdents subst vc.statement.raw⟩ }

/-- The name a binder introduces, when it introduces exactly one. -/
private def binderName? (b : TSyntax ``Lean.Parser.Term.bracketedBinder) : Option Name :=
  match b with
  | `(bracketedBinder| ($x:ident : $_)) => some x.getId
  | `(bracketedBinder| ($x:ident : $_ := $_)) => some x.getId
  | `(bracketedBinder| {$x:ident : $_}) => some x.getId
  | `(bracketedBinder| [$x:ident : $_]) => some x.getId
  | _ => none

/-- The discharger term for the instantiated `vc` (given in its generic form):
prove the VC with only the entries SMT sees replaced, using `tac`, then apply
that proof to the fixed values. Without an instantiation, `tac` itself. -/
def Module.proofInstantiateDischarger [Monad m] [MonadQuotation m] [MonadError m]
    (mod : Module) (vc : VCData VCMetadata) (tac : Term) : m Term := do
  let some pi := mod._proofInstantiation | return tac
  let some ps := vc.metadata.params? | return tac
  let some (act, prop) := vc.metadata.actionProperty? | return tac
  let seenEntries := pi.seenEntries (pi.seesFor act prop)
  let seen := ProofInstantiation.substOf seenEntries
  -- Instances SMT sees also occur in `hinv`, which the local solvers leave to
  -- `#gen_spec`'s (generic) simplification.
  let tac ← if seenEntries.isEmpty then pure tac
    else `(set_option veil.proofInstantiation.unfoldHypotheses true in $tac)
  let all := ProofInstantiation.substOf pi.entries
  let pairs := splitParams vc ps
  let rest := vc.params.extract ps.size vc.params.size
  -- The statement SMT proves: the entries it sees replaced, the others bound.
  let smtBinders ← (pairs.filter (fun (p, _) => !seen.contains p.name)).mapM
    fun (_, b) => return (⟨← substParamIdents seen b.raw⟩ : TSyntax ``Lean.Parser.Term.bracketedBinder)
  let smtStmt : Term := ⟨← substParamIdents seen vc.statement.raw⟩
  -- Its arguments, in the instantiated VC's context.
  let args : Array Term := (pairs.filter (fun (p, _) => !seen.contains p.name)).map
    fun (p, _) => all[p.name]?.getD (mkIdent p.name)
  let mut introNames : Array Ident := (pairs.filter (fun (p, _) => !all.contains p.name)).map
    fun (p, _) => mkIdent p.name
  for b in rest do
    let some n := binderName? b
      | throwError "prove_on_instantiation: unsupported VC binder {b}"
    introNames := introNames.push (mkIdent n)
  let restArgs := introNames.extract (introNames.size - rest.size) introNames.size
  let fullStmt : Term ← if rest.isEmpty then pure smtStmt else `(∀ $rest*, $smtStmt)
  let hTy : Term ← if smtBinders.isEmpty then pure fullStmt else `(∀ $smtBinders*, $fullStmt)
  let h := mkIdent `__veil_generic_vc
  if introNames.isEmpty then
    `(by have $h:ident : $hTy := $tac; exact @$h $args*)
  else
    `(by
        have $h:ident : $hTy := $tac
        intro $introNames*
        exact @$h $args* $restArgs*)

/-! ## The commands -/

private def Parameter.isInstantiable (p : Parameter) : Bool :=
  match p.kind with
  | .sort _ | .userParameter | .moduleTypeclass .sortAssumption | .moduleTypeclass .userDefined => true
  | _ => false

private def Parameter.isInstance (p : Parameter) : Bool :=
  p.kind matches .moduleTypeclass _

/-- The identifiers occurring in `stx`. -/
private partial def syntaxIdents (stx : Syntax) : Std.HashSet Name :=
  go stx {}
where
  go : Syntax → Std.HashSet Name → Std.HashSet Name
    | .ident _ _ n _, acc => acc.insert n
    | .node _ _ args, acc => args.foldl (fun acc a => go a acc) acc
    | _, acc => acc

/-- For an instance constant `c` of a structure class, one `rfl` lemma per data
field, fully applied: `∀ xs ys, C.f (c xs) ys = <the field's value> ys`.
Simp does not rewrite instance arguments, so SMT (via `smtSimp`) and hand
proofs reach the instance's operations through these. -/
private def mkFieldLemmas (c : Name) (lps : List Name) (xs : Array Expr) (tyE valE : Expr) :
    MetaM (Array Name) := do
  let .const cls us := tyE.getAppFn | return #[]
  let some info := getStructureInfo? (← getEnv) cls | return #[]
  let inst := mkAppN (mkConst c (lps.map Level.param)) xs
  let mut out := #[]
  for field in info.fieldNames do
    let some projFn := getProjFnForField? (← getEnv) cls field | continue
    let lhsFn := mkAppN (mkConst projFn us) (tyE.getAppArgs.push inst)
    let fieldTy ← inferType lhsFn
    if ← isProp fieldTy then continue
    let valFn ← whnfD (mkAppN (mkConst projFn us) (tyE.getAppArgs.push valE))
    let some stmt ← forallTelescopeReducing fieldTy (fun ys body => do
        if ← isProp body then return none
        let lhs := mkAppN lhsFn ys
        let rhs := (mkAppN valFn ys).headBeta
        unless ← isDefEq lhs rhs do return none
        return some (← mkForallFVars (xs ++ ys) (← mkEq lhs rhs),
          ← mkLambdaFVars (xs ++ ys) (← mkEqRefl lhs)))
      | continue
    let name := c ++ field
    addDecl <| .thmDecl { name, levelParams := lps, «type» := stmt.1, value := stmt.2 }
    out := out.push name
  return out

/-- Elaborate `val : ty` under `binders` and add it as a reducible constant
abstracted over the binders it uses. Returns the term applying it to them, and
the names of its field lemmas (see `mkFieldLemmas`). -/
private def mkInstantiationConstant (declName : Name)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (ty : Term) (val : Term) :
    TermElabM (Term × Array Name) := do
  Term.elabBinders binders fun xs => do
    let tyE ← Term.elabType ty
    let valE ← Term.elabTermEnsuringType val tyE
    Term.synthesizeSyntheticMVarsNoPostponing
    -- `inferInstance` reduces to the instance found, so that SMT can unfold it
    -- when it sees the instantiation.
    let valE ← whnfR (← instantiateMVars valE)
    let tyE ← instantiateMVars tyE
    if valE.hasMVar || tyE.hasMVar then
      throwError "prove_on_instantiation: could not fully elaborate {val} : {ty}"
    -- The binders it uses, closed under the binders their types use.
    let mut used : Std.HashSet FVarId := {}
    for x in xs do
      if valE.containsFVar x.fvarId! || tyE.containsFVar x.fvarId! then
        used := used.insert x.fvarId!
    for x in xs.reverse do
      if used.contains x.fvarId! then
        let xty ← inferType x
        for y in xs do
          if xty.containsFVar y.fvarId! then used := used.insert y.fvarId!
    let usedXs := xs.filter (used.contains ·.fvarId!)
    let value ← mkLambdaFVars usedXs valE
    let declType ← mkForallFVars usedXs tyE
    let lps := (collectLevelParams {} declType).params ++ (collectLevelParams {} value).params
    addDecl <| .defnDecl {
      name := declName, levelParams := lps.toList.eraseDups, «type» := declType, value,
      hints := .abbrev, «safety» := .safe }
    setReducibleAttribute declName
    let lemmas ← mkFieldLemmas declName (lps.toList.eraseDups) usedXs tyE valE
    let argIdents ← usedXs.mapM fun x => return mkIdent (← x.fvarId!.getUserName)
    -- A plain, fully qualified name: VC syntax is printed as the theorem text
    -- of hand proofs, where `mkCIdent`'s reserved scope would show as `✝`.
    return (← `(@$(mkIdent (`_root_ ++ declName)) $argIdents*), lemmas)

/-- Build the instantiation for `vals` (user-named parameters and their terms). -/
def Module.elabProofInstantiation (mod : Module) (vals : Array (Ident × Term)) :
    TermElabM (Array ProofInstantiationEntry × Array Name) := do
  for (x, _) in vals do
    match mod.parameters.find? (·.name == x.getId) with
    | none => throwErrorAt x "`{x.getId}` is not a parameter of this module"
    | some p =>
      unless p.isInstantiable do
        throwErrorAt x "`{x.getId}` cannot be instantiated: only `type`s, `param`s and `instantiate`d instances can"
  -- A value is elaborated where its parameter is bound, so it can only mention parameters
  -- declared before it.
  for (x, v) in vals do
    let some i := mod.parameters.findIdx? (·.name == x.getId) | continue
    let later := (mod.parameters.extract (i + 1) mod.parameters.size).map (·.name)
    for n in syntaxIdents v.raw do
      if later.contains n then
        throwErrorAt v "the value of `{x.getId}` mentions `{n}`, which is declared after \
          `{x.getId}`; a value can only mention parameters declared before it, so declare \
          `{x.getId}` after `{n}`"
  let ns ← getCurrNamespace
  let mut kept : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
  let mut entries : Array ProofInstantiationEntry := #[]
  let mut lemmas : Array Name := #[]
  for p in mod.parameters do
    let subst := ProofInstantiation.substOf entries
    let ty : Term := ⟨← substParamIdents subst p.type.raw⟩
    let given := vals.find? (·.1.getId == p.name) |>.map (·.2)
    -- Fixed parameters its type mentions: an instance about a fixed type is fixed too.
    let tyIdents := syntaxIdents p.type.raw
    let mentioned := entries.filter fun e => tyIdents.contains e.name
    let fixedByType := p.isInstantiable && p.isInstance && !mentioned.isEmpty
    if given.isNone && !fixedByType then
      kept := kept.push ⟨← substParamIdents subst (← p.binder).raw⟩
      continue
    let roots := if given.isSome && mentioned.isEmpty then #[p.name]
      else (mentioned.flatMap (·.roots)).toList.eraseDups.toArray
    let replacement ← if p.isInstance then
        let val ← given.getDM `(inferInstance)
        let (r, ls) ← withRef (given.getD p.type) <|
          mkInstantiationConstant (ns ++ `proof_inst ++ p.name) kept ty val
        lemmas := lemmas ++ ls
        pure r
      else
        let some val := given | unreachable!
        -- Check it now; VCs repeat the (cheap) term.
        let _ ← Term.elabBinders kept fun _ => do
          let tyE ← Term.elabType ty
          let _ ← Term.elabTermEnsuringType val tyE
          Term.synthesizeSyntheticMVarsNoPostponing
        pure val
    entries := entries.push { name := p.name, replacement, roots }
  return (entries, lemmas)

end Veil
