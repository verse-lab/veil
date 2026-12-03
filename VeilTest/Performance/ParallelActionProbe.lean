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

scoped elab "parallel_action_rendezvous%" participant:num : term => do
  rendezvous participant.getNat
  return mkConst ``Bool.true

/-- Elaborate the guard and its automatic arguments before signaling the other worker. -/
scoped elab "parallel_action_guard%" guard:term : term => do
  let value ← elabTerm guard (some (.sort .zero))
  rendezvous 1
  return value

end VeilTest.ParallelActionProbe
