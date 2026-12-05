module

public import VeilTest.Regression.ActionFiles.Enable

namespace Conditions
public abbrev usable (broken : Bool) : Prop := broken = false
end Conditions

veil module Counter
open Conditions
ghost relation healthy := broken = false
invariant [unbroken] healthy
temporal [canEnable] Enabled enable → Enabled enable
local notation "okFlag" => Conditions.usable
temporal [stillUsable] ⌜ okFlag broken ⌝ → ⌜ usable broken ⌝
end Counter
