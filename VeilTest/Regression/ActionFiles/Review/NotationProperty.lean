module
public import VeilTest.Regression.ActionFiles.Review.Notation
public import VeilTest.Regression.ActionFiles.State
open scoped TestNotation
veil module Counter
temporal [alwaysTrue] ⌜ selectedFlag ⌝
temporal [domain] ∀ x : FlagDomain, ⌜ x = true ∨ x = false ⌝
end Counter
