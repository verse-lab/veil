import Veil.Frontend.DSL.Action.Extract
import Lean

/-!
Symbolically execute Veil's own extracted actions. A closed instance fixes the theory and
label enumeration. State cells are initially unknown. Split only when reduction needs one.
-/
open Lean Meta Elab Term Veil

namespace ActionCodegen

structure Cell where
  name : String
  index : Option Nat
  bits : Nat
  shift : Nat
  size : Nat
  ctors : Array String
deriving ToJson, Inhabited

structure Rule where
  label : Nat
  g : Nat
  v : Nat
  w : Nat
  b : Nat
deriving ToJson, Inhabited

structure Column extends Cell where
  ty : Expr
  values : Array Expr
deriving Inhabited

structure Field where
  ty : Expr
  start : Nat
  count : Nat
  array : Bool
deriving Inhabited

structure Layout where
  ctor : Expr
  fields : Array Field
  cells : Array Column
  width : Nat
deriving Inhabited

private def smallNat (e : Expr) : MetaM Nat := do
  let some n := (← whnf e).rawNatLit? | throwError "expected a concrete Nat, got {e}"
  unless n ≤ 256 do throwError "field domain too large ({n})"
  return n

private def column (name : String) (index : Option Nat) (ty : Expr) (shift : Nat) :
    MetaM Column := do
  let ty ← whnf ty
  let mut values := #[]
  let mut ctors := #[]
  if ty.isAppOfArity ``Fin 1 then
    let size ← smallNat ty.appArg!
    for j in [:size] do
      let lt ← mkAppM ``LT.lt #[mkRawNatLit j, mkRawNatLit size]
      values := values.push (mkApp3 (mkConst ``Fin.mk) ty.appArg! (mkRawNatLit j) (← mkDecideProof lt))
  else
    let .const t [] := ty | throwError "unsupported field {name} of type {ty}"
    let .inductInfo ind ← getConstInfo t | throwError "expected an enumeration for {name}"
    for c in ind.ctors do
      let .ctorInfo info ← getConstInfo c | throwError "missing constructor {c}"
      unless info.numFields == 0 do throwError "expected a finite scalar at {name}, got {ty}"
      values := values.push (mkConst c)
      ctors := ctors.push c.toString
  let size := values.size
  unless 1 ≤ size ∧ size ≤ 256 do throwError "unsupported domain at {name}"
  let bits := (size - 1).log2 + 1
  return { name, index, ty, values, shift, size, bits, ctors }

private def layout (state : Expr) : MetaM Layout := do
  let state ← whnf state
  let some name := state.getAppFn.constName? | throwError "expected a Veil state"
  let names := getStructureFields (← getEnv) name
  let ctor := mkAppN (mkConst (name ++ `mk)) state.getAppArgs
  forallTelescope (← inferType ctor) fun args _ => do
    unless args.size == names.size do throwError "unsupported state {state}"
    let mut fields := #[]
    let mut cells := #[]
    let mut width := 0
    for x in args, f in names do
      let ty ← whnf (← inferType x)
      let mut scalar := ty
      let array := ty.isAppOfArity ``Subtype 2
      let mut count := 1
      if array then
        let α ← whnf ty.getAppArgs[0]!
        unless α.isAppOfArity ``Array 1 do throwError "unsupported subtype {ty}"
        let p := ty.appArg!.headBeta
        unless p.isLambda && p.bindingBody!.isAppOfArity ``Eq 3 do
          throwError "expected a sized Veil array at {f}"
        count ← smallNat p.bindingBody!.getAppArgs[1]!
        scalar := α.appArg!
      unless count > 0 do throwError "empty array at {f}"
      fields := fields.push { ty, start := cells.size, count, array }
      for i in [:count] do
        let c ← column f.toString (if array then some i else none) scalar width
        width := width + c.bits
        if width > 63 then throwError "packed state exceeds 63 bits at {f}"
        cells := cells.push c
    return ⟨ctor, fields, cells, width⟩

private def makeState (l : Layout) (cells : Array Expr) : MetaM Expr := do
  let mut result := l.ctor
  for f in l.fields do
    if f.array then
      let vals := (cells.extract f.start (f.start + f.count)).toList
      let a ← mkArrayLit l.cells[f.start]!.ty vals
      let eq ← mkEqRefl (mkRawNatLit f.count)
      let arr := mkAppN (mkConst ``Subtype.mk [.succ .zero]) (f.ty.getAppArgs ++ #[a, eq])
      result := mkApp result arr
    else result := mkApp result cells[f.start]!
  return result

private partial def strip (e : Expr) : Expr :=
  let e := e.headBeta.consumeMData
  if e.isLet then strip (e.letBody!.instantiate1 e.letValue!) else e

-- Some of Veil's list combinators use matchers rather than recursors directly.
-- Follow the discriminant until we reach the input cell that blocks reduction.
private partial def blocker (e : Expr) (fuel : Nat := 40) : MetaM MVarId := do
  let r ← whnf e
  if let some m ← getStuckMVar? r then return m
  if fuel == 0 then throwError "could not specialize {r.getAppFn}"
  if let .proj _ _ x := r.getAppFn then return ← blocker x (fuel-1)
  if let .const c us := r.getAppFn then
    let info ← getConstInfo c
    if let .recInfo ri := info then
      if let some major := r.getAppArgs[ri.getMajorIdx]? then
        return ← blocker major (fuel-1)
    if let some val := info.value? then
      let body := val.instantiateLevelParams info.levelParams us
      return ← blocker (mkAppN body r.getAppArgs).headBeta (fuel-1)
  throwError "unsupported reduction at {r.getAppFn}"

private def unpackState (l : Layout) (post : Expr) : MetaM (Array Expr) := do
  let post ← whnf post
  let mut result := #[]
  for f in l.fields, v in post.getAppArgs.extract l.ctor.getAppNumArgs post.getAppNumArgs do
    if f.array then
      let mut xs := Expr.proj ``Array 0 (.proj ``Subtype 0 v)
      for _ in [:f.count] do
        let pair ← whnf xs
        unless pair.isAppOf ``List.cons do throwError "could not reduce array update"
        result := result.push pair.getAppArgs[1]!
        xs := pair.getAppArgs[2]!
    else result := result.push v
  unless result.size == l.cells.size do throwError "unexpected state constructor"
  return result

private def success {σ : Type} (s : σ) : List Veil.Choice × DivM (Except Int Unit × σ) :=
  ([], .res (.ok (), s))

-- Rebuild the input and *all* outputs from the packed rule masks. The kernel
-- must agree on the entire result list, including [] for disabled branches.
-- Untested cells remain arbitrary local variables in this check.
private def checkPath (l : Layout) (act : Expr) (g v : Nat) (rules : Array Rule) : MetaM Unit := do
  withLocalDeclsDND (l.cells.map fun c => (c.name.toName, c.ty)) fun vars => do
    let fields (keep bits : Nat) (base : Array Expr) : MetaM (Array Expr) := do
      let mut xs := #[]
      for c in l.cells, x in base do
        let mask := (1 <<< c.bits) - 1
        let k := (keep >>> c.shift) &&& mask
        let b := (bits >>> c.shift) &&& mask
        if k == mask && b == 0 then xs := xs.push x
        else
          unless k == 0 && b < c.size do throwError "invalid update at {c.name}"
          xs := xs.push c.values[b]!
      return xs
    let pre ← fields ((1 <<< l.width) - 1 - g) v vars
    let state ← makeState l pre
    let lhs := mkApp act state
    let results ← rules.toList.mapM fun r => do
      let post ← makeState l (← fields r.w r.b pre)
      mkAppM ``success #[post]
    let elem ← inferType (← mkAppM ``success #[state])
    let rhs ← mkListLit elem results
    let env ← getEnv
    let ctx ← getLCtx
    let lt ← ofExceptKernelException (Kernel.check env ctx lhs)
    let rt ← ofExceptKernelException (Kernel.check env ctx rhs)
    unless (← ofExceptKernelException (Kernel.isDefEq env ctx lt rt)) &&
        (← ofExceptKernelException (Kernel.isDefEq env ctx lhs rhs)) do
      throwError "kernel rejected symbolic branch {lhs} = {rhs}"

private def lower (l : Layout) (label : Nat) (act : Expr)
    (xs : Array Expr) (g v : Nat) : MetaM (Except MVarId (Array Rule)) := do
  let mut rest := mkApp act (← makeState l xs)
  let mut rules := #[]
  for _ in [:1025] do
    let node ← whnf rest
    if node.isAppOf ``List.nil then
      checkPath l act g v rules
      return .ok rules
    unless node.isAppOf ``List.cons do return .error (← blocker node)
    let result := Expr.proj ``Prod 1 node.getAppArgs[1]!
    let outcome ← whnf (← mkAppM ``Veil.Extract.getExecutionResult #[result])
    unless outcome.isAppOf ``Veil.ExecutionResult.success do
      if outcome.isAppOf ``Veil.ExecutionResult.assertionFailure ||
          outcome.isAppOf ``Veil.ExecutionResult.divergence then
        throwError "assertions and divergence require the ordinary extractor"
      return .error (← blocker outcome)
    let post ← unpackState l outcome.getAppArgs.back!
    let mut w := 0
    let mut b := 0
    for c in l.cells, x in xs, y in post do
      let y ← whnf y
      if ← isDefEq x y then
        w := w ||| (((1 <<< c.bits) - 1) <<< c.shift)
      else
        let some idx ← c.values.findIdxM? (fun candidate => isDefEq candidate y)
          | return .error (← blocker y)
        b := b ||| (idx <<< c.shift)
    rules := rules.push { label, g, v, w, b }
    rest := node.getAppArgs[2]!
  throwError "too many outcomes for one action"

private partial def explore (l : Layout) (label : Nat) (act : Expr)
    (xs : Array Expr) (g v : Nat) (budget : IO.Ref Nat) : MetaM (Array Rule) := do
  let n ← budget.get
  if n == 0 then throwError "action specialization budget exceeded"
  budget.set (n-1)
  match ← lower l label act xs g v with
  | .ok rules => return rules
  | .error m =>
    let some i := xs.findIdx? (· == .mvar m) | throwError "unknown blocker"
    let c := l.cells[i]!
    let g := g ||| (((1 <<< c.bits) - 1) <<< c.shift)
    let mut rules := #[]
    for value in c.values, j in [:c.size] do
      let v := v ||| (j <<< c.shift)
      rules := rules ++ (← explore l label act (xs.set! i value) g v budget)
    return rules

private def compile (sys : Expr) (tag : String) : MetaM Unit := do
  unless !tag.isEmpty && tag.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') do
    throwError "expected a file name containing only letters, digits, underscores or hyphens"
  let ty ← whnf (← inferType sys)
  unless ty.isAppOf ``Veil.EnumerableTransitionSystem do throwError "expected an enumerable system"
  let l ← layout ty.getAppArgs[3]!
  let body := strip (← whnf sys).getAppArgs.back!
  let tr := strip (mkApp body ty.appArg!)
  unless tr.isLambda do throwError "expected a transition function"
  let call := strip tr.bindingBody!
  unless call.isAppOfArity ``Veil.Extract.transitionsOfLabelsRev 11 do
    throwError "unexpected dispatcher {call.getAppFn}"
  let args := call.getAppArgs
  unless args[8]! == mkBVar 0 && args[7]! == ty.appArg! &&
      !args[5]!.hasLooseBVars && !args[9]!.hasLooseBVars do
    throwError "expected the unmodified Veil state, theory and fixed label enumeration"
  let mk := args[6]!
  let acc := args[10]!
  unless mk.isLambda && mk.bindingBody!.isLambda && mk.bindingBody!.bindingBody! == mkBVar 1 &&
      acc.isAppOf ``Veil.Transitions.mk && acc.appArg!.isAppOf ``List.nil &&
      acc.appFn!.appArg!.isAppOf ``List.nil do
    throwError "expected the unlogged Veil dispatcher with an empty accumulator"
  let next := args[5]!
  let mut rest := args[9]!
  let mut rev := #[]
  for _ in [:1025] do
    let ls ← whnf rest
    if ls.isAppOf ``List.nil then break
    unless ls.isAppOf ``List.cons && rev.size < 1024 do throwError "unsupported label enumeration"
    rev := rev.push (← whnf ls.getAppArgs[1]!)
    rest := ls.getAppArgs[2]!
  let xs ← l.cells.mapM fun c => mkFreshExprSyntheticOpaqueMVar c.ty
  let mut rules := #[]
  let mut labels := #[]
  let budget ← IO.mkRef 4096
  for lbl in rev.reverse, i in [:rev.size] do
    let name := (← ppExpr (← reduce lbl)).pretty
    labels := labels.push name
    try
      let r ← explore l i (mkApp2 next lbl ty.appArg!) xs 0 0 budget
      rules := rules ++ r
    catch err => throwError "cannot lower {name}: {err.toMessageData}"
  if rules.isEmpty then throwError "no enabled action paths"
  let ir := Json.mkObj [("cells", toJson (l.cells.map (·.toCell))), ("width", toJson l.width),
    ("labels", toJson labels), ("rules", toJson rules)]
  logInfo m!"{tag}: {l.width} bits, {labels.size} labels, {rules.size} rules, {(4096 - (← budget.get) : Nat)} symbolic nodes"
  if let some out ← IO.getEnv "VEIL_ACTION_DIR" then
    IO.FS.writeFile (System.FilePath.mk out / s!"{tag}.json") ir.pretty

elab "#emit_actions " tag:str term:term : command => Lean.Elab.Command.liftTermElabM do
  let sys ← instantiateMVars (← elabTermAndSynthesize term none)
  withTransparency .all <| compile sys tag.getString

end ActionCodegen
