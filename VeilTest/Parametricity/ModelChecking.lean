module

public import Veil
public import VeilTest.ActionExecution
public meta import VeilTest.ActionExecution

/-!
# Model checking parametric actions

The internal mode `act` of a parametric procedure is generic in its monad. Extraction therefore
instantiates it at `VeilExecM` before extracting it, as `defineWp` does for `act.wp`; `act.ext`
keeps the parameters it always had. The first two modules are elaborated with the option off and
on, and the model checker explores the same states and finds the same counterexample.

Between them, the actions use what a parametric body consists of at `VeilExecM`: state reads and
field writes through the module's capability instances, `assertOp` and `assertSubtypeOp`
(`assert`, and `require` in a procedure), `VeilM.assume` and `VeilM.assumeSubtype` (`require` in an
action), picks, and a call to a procedure, which uses the procedure's extracted internal mode.
Two modules then show what changes with the option on: an action reads the canonical state, not
its representation. The last sections check that the extracted code runs on the representations
directly, cover calls and module parameters that the elaboration of parametric actions got wrong
at first, and run actions directly with `__veil_exec_action%`.

Model checking needs no VCs, so they are deferred and never generated.
-/

set_option linter.unusedVariables false
set_option veil.deferVCGeneration true

/-! ## With the option off -/

set_option veil.parametricActions false

veil module StatementsOff

type node
relation r : node → Bool
individual x : node
individual flag : Bool

#gen_state

after_init {
  r N := false
  x := *
  flag := false
}

procedure mark (n : node) {
  require h : ¬ r n
  r n := true
  assert h' : r n
  let k :| hk : r k
  return k
}

action set_r (n : node) {
  require h : ¬ r n
  let y ← mark n
  if y = n then
    assert r y
  x := y
  flag := true
}

action pick_one {
  let z :| r z
  x := z
}

invariant [flag_r] flag → r x

#gen_spec

/-- info: ✅ No violation (explored 6 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 2 } {}

/-- info: ✅ No violation (explored 15 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 3 } {}

end StatementsOff

veil module CounterexampleOff

type node
relation r : node → Bool
individual x : node
individual flag : Bool

#gen_state

after_init {
  r N := false
  x := *
  flag := false
}

procedure mark (n : node) {
  require h : ¬ r n
  r n := true
  assert h' : r n
  let k :| hk : r k
  return k
}

action set_r (n : node) {
  require h : ¬ r n
  let y ← mark n
  if y = n then
    assert r y
  x := y
  flag := true
}

action clear {
  r N := false
}

invariant [flag_r] flag → r x

#gen_spec

/--
error: ❌ Violation: safety_failure (violates: flag_r)
  State 0 (via init):
    choices: x = 0
    r = {}
    x = 0
    flag = false
  State 1 (via set_r(n=0)):
    choices: k = 0
    r = {0}
    x = 0
    flag = true
  State 2 (via clear):
    r = {}
    x = 0
    flag = true
-/
#guard_msgs in
#model_check interpreted { node := Fin 2 } {}

end CounterexampleOff

/-! ## With the option on -/

set_option veil.parametricActions true

veil module StatementsOn

type node
relation r : node → Bool
individual x : node
individual flag : Bool

#gen_state

after_init {
  r N := false
  x := *
  flag := false
}

procedure mark (n : node) {
  require h : ¬ r n
  r n := true
  assert h' : r n
  let k :| hk : r k
  return k
}

action set_r (n : node) {
  require h : ¬ r n
  let y ← mark n
  if y = n then
    assert r y
  x := y
  flag := true
}

action pick_one {
  let z :| r z
  x := z
}

invariant [flag_r] flag → r x

#gen_spec

-- The internal mode is generic in the monad.
/--
info: @set_r : {node : Type} →
  [node_dec_eq : DecidableEq node] →
    [node_inhabited : Inhabited node] →
      {__veil_m : Type → Type} →
        [__veil_cap_0 : MonadReader (Theory node) __veil_m] →
          [__veil_cap_1 : MonadLocal (State (FieldAbstractType node)) __veil_m] →
            [__veil_cap_2 :
                MonadFields State.Label (State.Label.toDomain node) (State.Label.toCodomain node) __veil_m] →
              [__veil_cap_3 : MonadAssert __veil_m] → node → NonDetT __veil_m Unit
-/
#guard_msgs in
#check @set_r

/-- info: ✅ No violation (explored 6 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 2 } {}

/-- info: ✅ No violation (explored 15 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 3 } {}

end StatementsOn

veil module CounterexampleOn

type node
relation r : node → Bool
individual x : node
individual flag : Bool

#gen_state

after_init {
  r N := false
  x := *
  flag := false
}

procedure mark (n : node) {
  require h : ¬ r n
  r n := true
  assert h' : r n
  let k :| hk : r k
  return k
}

action set_r (n : node) {
  require h : ¬ r n
  let y ← mark n
  if y = n then
    assert r y
  x := y
  flag := true
}

action clear {
  r N := false
}

invariant [flag_r] flag → r x

#gen_spec

/--
error: ❌ Violation: safety_failure (violates: flag_r)
  State 0 (via init):
    choices: x = 0
    r = {}
    x = 0
    flag = false
  State 1 (via set_r(n=0)):
    choices: k = 0
    r = {0}
    x = 0
    flag = true
  State 2 (via clear):
    r = {}
    x = 0
    flag = true
-/
#guard_msgs in
#model_check interpreted { node := Fin 2 } {}

end CounterexampleOn

/-! ## Reading the representation

With the option off, `touch` in `BreakAbstraction.lean` observes the field representation:
the default map changes from `{}` to `{0 ↦ 0}`, so `flag` becomes `false`. With the option on,
`__veil_state` is the canonical state, `touch` compares functions, and there is no violation. -/

veil module TouchOn

type node
function f : node → Nat
individual flag : Bool
#gen_state

after_init {
  flag := true
}

action touch (n : node) {
  let before := __veil_state.f
  f n := f n
  if __veil_state.f = before then
    flag := true
  else
    flag := false
}

invariant [flag_true] flag = true

#gen_spec

/-- info: ✅ No violation (explored 2 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 1 } {}

end TouchOn

/-! The concrete state is out of reach: neither its type nor `get` is available. -/

veil module TouchPrimeOn

type node
function f : node → Nat
individual flag : Bool
#gen_state

after_init {
  flag := true
}

/-- error: Error in action touch': Unknown identifier `χ` -/
#guard_msgs in
action touch' (n : node) {
  let s ← get
  let before := (IsSubStateOf.getFrom s : State χ).f
  f n := f n
  flag := true
}

/--
error: Error in action rawGet: mvar(s) exist in the elaborated expression. Consider adding more type annotations.
-/
#guard_msgs in
action rawGet (n : node) {
  let s ← get
  flag := true
}

end TouchPrimeOn

/-! ## The extracted code

Extraction runs a parametric action's capabilities as the concrete path runs its state accesses:
a read is `getThen` and a write `modifyGetThen` of the module's state, and each field is read and
written through its representation's own operations (`VeilMultiExecM.go_getLocal_bind` and
`setField_eq_modifyGet`, then the abstraction of the state, a plain constructor, is unfolded).
Nothing of the capabilities, the abstraction of the state, or the generic field representation is
left to run. -/

open Lean in
/-- A subterm of `e` satisfying `p` that runs: not in a binder type, and of a
`ConstrainedExtractResult`, only its `val`. Its other arguments, among them the action it is about,
are its type's, and its proof is about that action. -/
private meta partial def findRunning? (p : Expr → Bool) (e : Expr) : Option Expr :=
  if p e then some e
  else if e.isAppOf ``MultiExtractor.ConstrainedExtractResult.val then findRunning? p e.appArg!
  -- `ConstrainedExtractResult.mk … val proof`
  else if e.isAppOf ``MultiExtractor.ConstrainedExtractResult.mk then
    findRunning? p (e.getArg! (e.getAppNumArgs - 2))
  else match e with
    | .app f a => findRunning? p f <|> findRunning? p a
    | .lam _ _ b _ => findRunning? p b
    | .letE _ _ v b _ => findRunning? p v <|> findRunning? p b
    | .mdata _ b | .proj _ _ b => findRunning? p b
    | _ => none

open Lean Elab Command Meta in
/-- Fail if what an extracted definition runs still goes through a capability, the module's
abstraction or field update, or the generic `FieldRepresentation`. -/
elab "#guard_runs_concrete " ext:ident : command => do
  let extName ← resolveGlobalConstNoOverload ext
  let isLeftover : Expr → Bool
    | .const n _ =>
      n == ``Veil.MonadLocal.getLocal || n == ``Veil.MonadFields.setField ||
        n == ``Veil.FieldRepresentation.get || n == ``Veil.FieldRepresentation.setSingle ||
        (n matches .str _ "__veil_abstract" | .str _ "__veil_setField" | .str _ "instFieldRepresentation")
    | _ => false
  if let some e := findRunning? isLeftover (← getConstInfoDefn extName).value then
    throwError "{extName} still runs {e}"

namespace StatementsOn

#guard_runs_concrete initializer.ext.extracted
#guard_runs_concrete mark.extracted
#guard_runs_concrete set_r.ext.extracted
#guard_runs_concrete pick_one.ext.extracted

end StatementsOn

/-! ## Calls and parameters

No argument of `reset` mentions a sort: a call infers the module's parameters from the monad, whose
theory `MonadReader` determines (its `outParam`), as `IsSubReaderOf` does on the concrete path. This
holds wherever the call is elaborated, also under `delta%`, which unfolds it at once. A local may be
named `id`, as the type pins of a field write must not refer to it. -/

veil module Calls

type node
type value
individual owner : node
relation seen : node → value → Bool

#gen_state

after_init {
  owner := *
  seen N V := false
}

procedure reset {
  seen N V := false
}

action wipe {
  reset
}

action wipe_unfolded {
  let program := delta% reset
  program
}

action mark (id : node) (v : value) {
  seen id v := true
  owner := id
}

invariant [owner_any] owner = owner

#gen_spec

/-- info: ✅ No violation (explored 26 states) -/
#guard_msgs in
#model_check interpreted { node := Fin 2, value := Fin 2 } {}

end Calls

/-! A module parameter's type may postpone an instance, here `OfNat Nat 1`; the external mode
is built over the module's parameters after synthesizing it. -/

veil module NumeralInParameter

param bound : Nat
type ProcessSet
instantiate pSet : TSet (Fin (bound + 1)) ProcessSet
individual last : Fin (bound + 1)
#gen_state

after_init {
  last := 0
}

action step (i j : Fin (bound + 1)) {
  require i < j
  last := j
}

invariant [last_any] last = last

#gen_spec

/-- info: ✅ No violation (explored 3 states) -/
#guard_msgs in
#model_check interpreted { bound := 2, ProcessSet := OrdList _ } {}

end NumeralInParameter

/-! ## Running actions directly

`__veil_exec_action%` runs every term at `VeilExecM .internal`, since extraction does not look at
the mode index of `VeilExecM` (`ConstrainedExtractResult.require_VeilM`). The internal mode of a
parametric procedure, generic in its monad, runs alone or inside a `do` block, and asserts its
`require`; the external mode of an action assumes it. With the option off, `ProofBindersSMT` runs
`act.ext` at `.internal` the same way.

No argument mentions the sort `node`, which only the capabilities do: the monad determines it, as
in a call (2c report, problem 11). -/

open VeilTest.ActionExecution

veil module ExecuteDirectly

type node
individual k : Nat
individual owner : node

#gen_state

after_init {
  k := 0
  owner := *
}

procedure predecessor (v : Nat) {
  require 0 < v
  return v - 1
}

action consume {
  require 0 < k
  k := k - 1
}

invariant [k_any] k = k

#gen_spec

#guard exactlyOneSuccess (__veil_exec_action% { node := Fin 2 } {} { k := 0, owner := 0 } (predecessor 3)) fun v _ => v == 2

def predecessorFailure := __veil_exec_action% { node := Fin 2 } {} { k := 0, owner := 0 } (predecessor 0)
#guard predecessorFailure.length == 1 && hasAssertionFailure predecessorFailure fun _ s => s.k == 0

#guard exactlyOneSuccess
    (__veil_exec_action% { node := Fin 2 } {} { k := 0, owner := 0 } (do let v ← predecessor 3; predecessor v))
    fun v _ => v == 1

#guard exactlyOneSuccess (__veil_exec_action% { node := Fin 2 } {} { k := 2, owner := 0 } consume.ext) fun _ s => s.k == 1
#guard hasNoExecutions (__veil_exec_action% { node := Fin 2 } {} { k := 0, owner := 0 } consume.ext)

end ExecuteDirectly
