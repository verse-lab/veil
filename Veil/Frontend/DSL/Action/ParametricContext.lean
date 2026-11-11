module

public meta import Veil.Util.Meta

public meta section

open Lean

namespace Veil

/-- The local declaration marking the body of a parametric action. Like the action-body marker
of `DoElab/Context.lean`, it survives in the local context of postponed continuations. -/
def parametricActionMarkerName : Name := mkVeilImplementationDetailName `parametric_action

/-- Whether the local context is inside the body of a parametric action. -/
def inParametricAction [Monad m] [MonadLCtx m] : m Bool :=
  return ((← getLCtx).findDeclRev? fun decl =>
    if decl.userName == parametricActionMarkerName then some () else none).isSome

end Veil
