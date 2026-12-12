module

public meta import Veil.Frontend.DSL.Module.Util.LocalRProp
public meta import Veil.Frontend.DSL.Infra.EnvExtensions

/-- Combine independent frame proofs for both outcomes of a conditional WP. -/
public theorem Veil.frameIte (c : Prop) [Decidable c] (p q : Prop) (hp : p) (hq : q) :
    if c then p else q := by split <;> assumption

public meta section

namespace Veil
open Lean Meta Elab Tactic

register_option veil.frame : Bool := {
  defValue := true
  descr := "Use structural frame proofs first for supported invariant preservation VCs."
}

/-- Control flow between the extracted WP's parameters and its postcondition calls. -/
inductive FramePath where
  | post
  | binders (count : Nat) (rest : FramePath)
  | branch (yes no : FramePath)

structure FrameAction where
  path : FramePath
  changed : Array Nat

/-- Inspect each return state. A field must be its original projection in every branch
to count as unchanged. The depth tracks guards and choices binding variables in the WP. -/
private partial def framePath? (env : Environment) (state : Name) (fields : Nat)
    (body : Expr) (depth : Nat) : Option FrameAction := do
  let body := body.consumeMData
  if body.isForall then
    let mut tail := body
    let mut n := 0
    while tail.isForall do
      tail := tail.bindingBody!.consumeMData
      n := n + 1
    let rest ← framePath? env state fields tail (depth + n)
    return { rest with path := .binders n rest.path }
  -- A shared condition adds a bound variable; frameKeep unfolds the corresponding letEq.
  if body.isAppOfArity ``letEq 4 then
    let .lam _ _ inner _ := body.appArg!.consumeMData | none
    return ← framePath? env state fields inner (depth + 1)
  if body.isAppOfArity ``ite 5 then
    let_expr ite _ _ _ yes no := body | none
    let left ← framePath? env state fields yes depth
    let right ← framePath? env state fields no depth
    return ⟨.branch left.path right.path, left.changed ++ right.changed.filter (!left.changed.contains ·)⟩
  -- The final three binders of the extractor are post, reader, and state.
  let st := mkBVar depth
  guard (body.getAppFn == mkBVar (depth + 2))
  let #[_, rd, next] := body.getAppArgs | none
  guard (rd == mkBVar (depth + 1))
  if next == st then return ⟨.post, #[]⟩
  guard (next.getAppFn.isConstOf (state ++ `mk))
  let args := next.getAppArgs
  guard (fields ≤ args.size)
  let changed : Array (Option Nat) := (args.extract (args.size - fields) args.size).mapIdx fun i e =>
    let sameField : Bool := match e.consumeMData.eta with
      | .proj struct idx obj => struct == state && idx == i && obj == st
      | .app f obj => (env.getProjectionFnInfo? (f.getAppFn.constName?.getD .anonymous)).any
          (fun p => p.ctorName == (state ++ `mk) && p.i == i && obj == st)
      | _ => false
    match sameField with | true => none | false => some i
  return ⟨.post, changed.reduceOption⟩

def frameAction? (env : Environment) (act state : Name) (fields : Nat) : Option FrameAction := do
  let .defnInfo info ← env.find? (toWpLocalPredName act) | none
  framePath? env state fields info.value.getLambdaBody 0

/-- The module predicate whose `LocalRProp` instance `inst` is (`p.instLocalRProp …`), if any. -/
private def localRPropOwner? (inst : Expr) : Option Name := do
  let .const c _ := inst.getAppFn | none
  guard (c.components.getLast? == some `instLocalRProp)
  return c.getPrefix

/-- Whether `c` is a module's `LocalRProp.core` projection. -/
private def isLocalRPropCore (c : Name) : Bool :=
  c.components.reverse.take 2 == [`core, `LocalRProp]

mutual
/-- The loose bound variables of `e` above `off` binders, as indices below them. An application of
another module predicate's `LocalRProp.core` to the fields (how a clause's core uses a ghost
definition) reads only the fields that predicate's own core reads, recursively, while `fuel`
lasts. Anything else counts every variable it mentions, as before. -/
private partial def readsIn (env : Environment) (fields fuel : Nat) (e : Expr) (off : Nat)
    (acc : Std.HashSet Nat) : Std.HashSet Nat :=
  if !e.hasLooseBVars then acc else
  match e with
  | .bvar i => if i ≥ off then acc.insert (i - off) else acc
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let through : Option (Std.HashSet Nat) := do
      guard (fuel > 0)
      let .const c _ := fn | none
      guard (isLocalRPropCore c && args.size > fields)
      let owner ← localRPropOwner? args[args.size - fields - 1]!
      let inner ← readsOf? env owner fields (fuel - 1)
      -- The arguments before the fields (module parameters, the predicate, its instance) are read
      -- as they are; of the fields, only those the owner's core reads.
      let acc := (args.extract 0 (args.size - fields)).foldl (fun acc a => readsIn env fields fuel a off acc) acc
      return inner.fold (init := acc) fun acc k =>
        if k < fields then readsIn env fields fuel args[args.size - 1 - k]! off acc else acc
    match through with
    | some acc => acc
    | none => args.foldl (fun acc a => readsIn env fields fuel a off acc) (readsIn env fields fuel fn off acc)
  | .lam _ t b _ | .forallE _ t b _ => readsIn env fields fuel b (off + 1) (readsIn env fields fuel t off acc)
  | .letE _ t v b _ =>
    readsIn env fields fuel b (off + 1) (readsIn env fields fuel v off (readsIn env fields fuel t off acc))
  | .mdata _ b | .proj _ _ b => readsIn env fields fuel b off acc
  | _ => acc

/-- The fields (loose bound variable indices of its core, below the field binders) that module
predicate `inv`'s core reads. -/
private partial def readsOf? (env : Environment) (inv : Name) (fields fuel : Nat) : Option (Std.HashSet Nat) := do
  let .defnInfo info ← env.find? (inv ++ `instLocalRProp) | none
  let inst := info.value.getLambdaBody
  -- LocalRProp.mk ends in the field function and its representation theorem.
  let args := inst.getAppArgs
  guard (args.size ≥ 2)
  let mut core := args[args.size - 2]!
  for _ in [:fields] do
    let .lam _ _ body _ := core | none
    core := body
  return readsIn env fields fuel core 0 {}
end

/-- Inspect the generated field-level predicate without unfolding its body. A ghost definition it
uses reads only the fields that definition reads (recursively, through their `LocalRProp`
instances); any other opaque use, including passing fields to another predicate, counts as a read
of every field passed. -/
def frameReads? (env : Environment) (inv : Name) (fields : Nat) : Option (Std.HashSet Nat) :=
  readsOf? env inv fields 16

/-- `frameReads?` looking through at most `fuel` nested ghost definitions; past that, a use counts as
reading every field passed. -/
def frameReadsWithFuel? (env : Environment) (inv : Name) (fields fuel : Nat) : Option (Std.HashSet Nat) :=
  readsOf? env inv fields fuel

/-- `e` with every `letEq v f` replaced by `f v`, beta-reduced (its definition). -/
private partial def unfoldLetEq (e : Expr) : Expr :=
  let e' := e.replace fun x =>
    if x.isAppOfArity ``letEq 4 then some (mkApp x.appArg! (x.getArg! 2)).headBeta else none
  if e' == e then e else unfoldLetEq e'

private def projectionProof (pre : Expr) (index count : Nat) (rd st : Expr) : MetaM Expr :=
  withLocalDeclD `h (mkApp2 pre rd st) fun h => do
    let mut proof := h
    for _ in [:index] do proof := .proj ``And 1 proof
    if index + 1 < count then proof := .proj ``And 0 proof
    mkLambdaFVars #[rd, st, h] proof

/-- Follow the same WP shape on the specialized clause, using its pre-state proof at each leaf. -/
private def frameKeep (path : FramePath) (wp h : Expr) : MetaM Expr := do
  match path with
  | .post => return h
  | .binders n rest =>
    forallBoundedTelescope wp (some n) fun guards tail => do
      mkLambdaFVars guards (← frameKeep rest tail h)
  | .branch yes no =>
    let some body ← whnfUntil wp ``ite | throwError "expected a conditional frame WP"
    let_expr ite _ cond inst left right := body | throwError "expected a conditional frame WP"
    return mkApp6 (mkConst ``frameIte) cond inst left right
      (← frameKeep yes left h) (← frameKeep no right h)

/-- Construct the frame certificate directly out of previously checked
definitions. No simplifier, typeclass search, or proof search on the VC. -/
private def frameProof (mod : Module) (target : Expr) : MetaM Expr := do
  let_expr VeilM.meetsSpecificationIfSuccessfulAssuming _ ρ σ _ act assu pre post := target
    | throwError "expected an invariant preservation WP"
  let some actName := act.getAppFn.constName? | throwError "expected a named action"
  let some postName := post.getAppFn.constName? | throwError "expected a named invariant"
  let env ← getEnv
  let some preName := pre.getAppFn.constName? | throwError "expected pre-state invariants"
  let ns := preName.getPrefix
  unless preName == ns ++ assembledInvariantsName do
    throwError "expected the assembled pre-state invariants"
  let nf := mod.mutableComponents.size
  let nt := mod.immutableComponents.size
  let some shape := frameAction? env actName (ns ++ stateName) nf | throwError "unsupported frame WP"
  let some reads := frameReads? env postName (nt + nf) | throwError "no field-level invariant"
  unless shape.changed.all (fun i => !reads.contains (nf - 1 - i)) do
    throwError "action updates a field used by the invariant"
  let some index := mod.invariants.findIdx? (fun p => ns ++ p.name == postName)
    | throwError "expected a clause of Invariants"
  let postInst := mkAppN (mkConst (postName ++ `instLocalRProp)) post.getAppArgs
  let success := mkLambda `_ .default (mkConst ``Int) (mkConst ``True)
  let postFn := mkLambda `_ .default (mkConst ``Unit) (post.liftLooseBVars 0 1)
  let hwp := mkAppN (mkConst (toWpLocalEqName actName)) (act.getAppArgs ++ #[success, postFn, postInst])
  withLocalDeclD `rd ρ fun rd => withLocalDeclD `st σ fun st => do
    let hwpType ← inferType (mkApp2 hwp rd st)
    let some (_, _, rhs) := hwpType.eq? | throwError "expected extracted WP equality"
    -- The abstract WP is applied to the handler, continuation, reader, and state.
    let pred := rhs.getBoundedAppFn 4
    let extract ← projectionProof pre index mod.invariants.size rd st
    let bridge := mkAppN (mkConst (ns ++ frameTheoremName))
      (post.getAppArgs.take mod.parameters.size ++ #[act, assu, pre, post, postInst, pred, extract, hwp])
    let .forallE _ keepType _ _ ← inferType bridge | throwError "expected frame premise"
    let keep ← forallBoundedTelescope keepType (some (nt + nf + 1)) fun fields wp => do
      mkLambdaFVars fields (← frameKeep shape.path (unfoldLetEq wp) fields.back!)
    return mkApp bridge keep

/-- Build a closed witness for an already elaborated VC. -/
def mkFrameProof (mod : Module) (goalType : Expr) : MetaM Expr := do
  let proof ← forallTelescope goalType fun params body => do
    mkLambdaFVars params (← frameProof mod body)
  let env ← getEnv
  let lctx ← getLCtx
  let .ok actual := Kernel.check env lctx proof | throwError "invalid frame certificate"
  unless actual == goalType || Kernel.isDefEqGuarded env lctx actual goalType do
    throwError "frame certificate has the wrong type"
  return proof

/-- Close a raw invariant-preservation VC by returning its pre-state clause
under the action's guards when the clause's fields are unchanged. -/
elab "veil_frame" : tactic => liftMetaTactic fun goal => goal.withContext do
  goal.assign (← mkFrameProof (← getCurrentModule) (← goal.getType))
  return []

end Veil
