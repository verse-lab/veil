module
public import VeilTest.Regression.ActionFiles.State

-- This action depends only on the common state file.
veil module Counter
action disable { enabled := false }
end Counter
