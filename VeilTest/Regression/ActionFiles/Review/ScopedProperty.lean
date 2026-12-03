module
public import VeilTest.Regression.ActionFiles.State
public class Choice where
  value : Bool
public instance (priority := low) : Choice := ⟨false⟩
namespace AsDeclared
public scoped instance : Choice := ⟨true⟩
end AsDeclared
@[expose] public def choice [c : Choice] : Bool := c.value

veil module Counter
open scoped AsDeclared
example : choice = true := rfl
temporal [chosen] ⌜ choice = true ⌝
end Counter
