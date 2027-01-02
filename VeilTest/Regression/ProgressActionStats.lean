module

public import Veil
public meta import Veil
import all Veil.Core.UI.Widget.ProgressViewer

open Lean Veil Veil.ModelChecker Veil.ModelChecker.Concrete

/-!
Action statistics carry the `Display` of their labels, and the progress panel groups them by the
label's constructor, which is the action: each label of an action shows its arguments as a trace
shows them. An action whose labels generated no state is never enabled. A label that is not a
constructor is an action of its own.
-/

veil module ProgressActionStats

individual x : Bool

#gen_state

after_init {
  x := false
}

action flip {
  x := !x
}

action set (v : Bool) {
  x := v
}

invariant true

#gen_spec

end ProgressActionStats

/--
info: flip 0/0: [] 0/0
set 2/1: [v=false] 0/0, [v=true] 2/1
never enabled: [flip]
step 1 1/1: [] 1/1
flip 4/1: [] 4/1
set 11/5: [v=false] 5/2, [v=true] 6/3
-/
#guard_msgs in
#eval do
  -- An action with its states generated/distinct, then each of its labels: arguments and counts
  let describe (g : ActionGroup) : String :=
    let variants := g.variants.map fun ((args, st) : String × ActionStatDisplay) =>
      s!"[{args}] {st.statesGenerated}/{st.distinctStates}"
    s!"{g.baseName} {g.totalGenerated}/{g.totalDistinct}: {", ".intercalate variants}"
  -- The statistics that the model checker keeps for the module's labels
  let s := Lace.LabelTable.replicate (κ := ProgressActionStats.Label) (default : Lace.ActionStat)
  let s := Lace.LabelTable.modify (ProgressActionStats.Label.set true) (Lace.ActionStat.increment true) s
  let s := Lace.LabelTable.modify (ProgressActionStats.Label.set true) (Lace.ActionStat.increment false) s
  let groups := groupActionStats (ActionStatDisplay.ofTable (κ := ProgressActionStats.Label) s)
  groups.forM fun g => IO.println (describe g)
  IO.println s!"never enabled: {getNeverEnabledActions groups ["flip", "set"]}"
  (groupActionStats [{ statesGenerated := 1, distinctStates := 1, label := .str "step 1" }]).forM
    fun g => IO.println (describe g)
  -- The parallel search keeps the two counts in tables of their own, and combines them label by label
  let table (counts : List (ProgressActionStats.Label × Nat)) :=
    counts.foldl (init := Lace.LabelTable.replicate (κ := ProgressActionStats.Label) 0)
      fun t ((label, n) : ProgressActionStats.Label × Nat) => Lace.LabelTable.modify label (· + n) t
  let s := Lace.LabelTable.zipWith (κ := ProgressActionStats.Label) Lace.ActionStat.mk
    (table [(.flip, 4), (.set false, 5), (.set true, 6)]) (table [(.flip, 1), (.set false, 2), (.set true, 3)])
  (groupActionStats (ActionStatDisplay.ofTable (κ := ProgressActionStats.Label) s)).forM
    fun g => IO.println (describe g)
