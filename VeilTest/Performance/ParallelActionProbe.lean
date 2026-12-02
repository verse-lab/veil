module

public meta import Lean

open Lean Elab Term

namespace VeilTest.ParallelActionProbe

private meta initialize started : IO.Ref (Bool × Bool) ← IO.mkRef (false, false)

/-- The probe succeeds only if both term elaborators enter before either
returns. Its timeout bounds a failure when scheduling regresses. -/
scoped elab "parallel_action_rendezvous%" participant:num : term => do
  started.modify fun (left, right) =>
    if participant.getNat == 0 then (true, right) else (left, true)
  for _ in [:1000] do
    if (← started.get) == (true, true) then return mkConst ``Bool.true
    IO.sleep 10
  throwError "the other action body did not start"

end VeilTest.ParallelActionProbe
