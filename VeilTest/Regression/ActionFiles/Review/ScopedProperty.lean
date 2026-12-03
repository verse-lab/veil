module
public import VeilTest.Regression.ActionFiles.State
public class Choice where
  value : Bool
public instance (priority := low) : Choice := ⟨false⟩
namespace AsDeclared
public scoped instance chosenInstance : Choice := ⟨true⟩
end AsDeclared
@[expose] public def choice [c : Choice] : Bool := c.value

namespace SourceHelper
public abbrev laterPredicate (_ : Bool) : Prop := True
end SourceHelper

veil module Counter
open SourceHelper
open scoped AsDeclared
example : choice = true := rfl
temporal [helper] ⌞ laterPredicate false ⌟
temporal [chosen] ⌜ choice = true ⌝
temporal [typedChoice] ∀ b : Bool, ⌜ b = true ∨ b = false ⌝ ∧ ⌜ choice = true ⌝

-- The implicit binder must keep the same scoped instance as the annotated one.
temporal [inferredChoice] ∀ b, ⌜ b = true ∨ b = false ⌝ ∧ ⌜ choice = true ⌝
temporal [inferredProof] ∀ b, ⌜ choice = b ⌝ → ⌜ true = b ⌝
temporal [nestedChoice] ∀ b, ∃ c, ⌜ c = b ∧ b = true ⌝ ∨ ⌜ b = false ⌝
temporal [forwardConstrained] ∀ b, ⌜ b = true ⌝ → Enabled (laterSelect b)

/-- error: cannot infer the type of temporal binder `x` in this file. Write `x : T` to specify the domain. -/
#guard_msgs in
temporal [uninferable] ∃ x, ⌜ x = x ⌝
-- The failed declaration must leave the same name available for a corrected formula.
temporal [uninferable] ∃ x : Bool, ⌜ x = true ⌝

-- Its signature is supplied only by the assembler.
/-- error: cannot infer the type of temporal binder `x` in this file. Write `x : T` to specify the domain. -/
#guard_msgs in
temporal [forwardOnly] ∀ x, Enabled (laterSelect x)

-- The signature is available for this action. The other action is supplied
-- by a sibling that the property file does not import.
action select (want _spare : Bool) {
  require want
  enabled := true
}
temporal [selected] Enabled (select choice ·)
temporal [forwardArg] Enabled (laterSelect choice)
local macro "fragmentChoice" : tlfml => `(tlfml| ⌜ choice = true ⌝)
temporal [macroChoice] fragmentChoice
temporal (only := verify) [boundedChoice] ⋀ b ∈ [true], ⌞ choice = b ⌟
temporal [forward] Enabled enable → ⌞ choice = true ⌟
end Counter
