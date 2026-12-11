module

public import VeilTest.Regression.ActionFiles.ClashingProperty
public import VeilTest.Regression.ActionFiles.Properties

-- Both files declared a pending formula. There is no Lean constant of this
-- name yet, so the Veil merge itself must diagnose the conflict.
/-- error: canEnable is already declared (as a temporalProperty) in module Counter. Cannot redeclare it! -/
#guard_msgs in
veil module Counter

-- The failure to open Counter must leave Lean's namespace stack intact.
veil module AfterConflict
end AfterConflict
