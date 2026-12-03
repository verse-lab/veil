module

public meta import Lean

open Lean Elab Term

namespace VeilTest.ParallelActionProbe

private meta initialize started : IO.Ref (Bool × Bool) ← IO.mkRef (false, false)

/-- The probe succeeds only if both term elaborators enter before either
returns. Its timeout bounds a failure when scheduling regresses. -/
private meta def rendezvous (participant : Nat) : TermElabM Unit := do
  started.modify fun (left, right) =>
    if participant == 0 then (true, right) else (left, true)
  for _ in [:1000] do
    if (← started.get) == (true, true) then return
    IO.sleep 10
  throwError "the other action body did not start"

/-- Instrument normal parenthesized expressions in the two probe bodies. The
scheduler sees ordinary action syntax. The second probe elaborates the ghost
call and its automatic arguments before releasing the first body. -/
@[term_elab Lean.Parser.Term.paren] public meta def observeProbe : TermElab := fun stx expectedType? => do
  let some decl ← getDeclName? | throwUnsupportedSyntax
  let `(($e:ident)) := stx | throwUnsupportedSyntax
  let i ← match decl, e.getId with
    | `Rendezvous.helper.do, `signalLeft => pure 0
    | `Rendezvous.independent.do, `observed => pure 1
    | _, _ => throwUnsupportedSyntax
  let value ← elabTerm e expectedType?
  rendezvous i
  return value

end VeilTest.ParallelActionProbe
