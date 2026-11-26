module

public import Veil

set_option veil.parametricActions true

-- Regression: in a parametric action, the read of a function field inside an instance argument
-- (here the `Decidable` instances of `require alive n` and `if alive n`) used to be left as a
-- beta-redex `(fun k => FinmapLike.get … (State.crashed s) k) n`, since no `dsimp` visits instance
-- arguments after the reads are specialized.
veil module ParametricInstanceFieldRead

type node
function crashed (n : node) : Bool

#gen_state

ghost relation alive (n : node) := ¬crashed n

after_init { crashed N := false }

action crash (n : node) {
  require alive n
  crashed n := true
}

action poke (n : node) {
  if alive n then crashed n := true
}

invariant true
#gen_spec
#gen_executable

-- A redex found inside the value has loose bound variables, which only the raw form can show.
set_option pp.rawOnError true in
open Lean Meta in
run_meta do
  for name in [``crash.ext.extracted, ``poke.ext.extracted] do
    if let some redex := (← getConstInfoDefn name).value.find? (·.isHeadBetaTarget) then
      throwError "{name} should not contain the beta-redex{indentExpr redex}"

end ParametricInstanceFieldRead
