import Veil.Core.Tools.LivenessMC.Assembly.Rows

/-!
Use the same Paxos snapshot for the assembly actions and Lasso's model
table. No transition graph or model IDs are supplied to the checker.
-/

namespace Paxos.LassoModel
open Lasso Veil.LivenessMC.Assembly

@[extern "veil_paxos_initial"]
opaque initial (acceptors values maxBallot : UInt64) : ByteArray

/-- TypeOK of the source and all destinations in the order of Veil's `tr`. -/
@[extern "veil_paxos_step"]
opaque step (acceptors values maxBallot : UInt64) (snapshot : @& ByteArray) :
    Bool × Array ByteArray

@[extern "veil_lasso_interned"] private opaque native : Invoke

/-- The benchmark property is □ TypeOK. It has one state atom and no
action atoms, so every transition has an empty edge label. -/
def check (a v n : UInt64) (leanSearch : Bool) : IO (EmptinessResult (ByteArray × Nat)) := do
  let roots := [initial a v n]
  let expand : LSys.StepFn Nat ByteArray := fun s =>
    let (ok, children) := step a v n s
    (children.map (∅, ·), if ok then {0} else ∅)
  let φ : Formula Nat := .always (.atom 0)
  let isEdge := fun _ : Nat => false
  if leanSearch then
    return InternNat.checkFair φ roots expand isEdge
  Veil.LivenessMC.Assembly.checkFair native φ roots expand isEdge

end Paxos.LassoModel
