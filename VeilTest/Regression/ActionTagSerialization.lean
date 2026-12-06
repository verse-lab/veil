module

public import VeilTest.Regression.GroupedLabelWitnesses
meta import VeilTest.Regression.GroupedLabelWitnesses

veil module At244Actions
individual done : Bool
after_init { done := false }

open Lean in
local macro "numbered_actions" : command => do
  let cmds ← (Array.range 243).mapM fun i => do
    let name := mkIdent (.mkSimple s!"act{i}")
    `(command| action $name:ident { require false })
  return ⟨mkNullNode (cmds.map (·.raw))⟩

numbered_actions
action finish { done := true }
invariant true
#gen_spec
end At244Actions

-- Use the generated instances from a client's scope, including two different
-- 245-action modules whose last tags have the same index.
private def hasName [Repr α] [Lean.ToJson α] (tag : α) (name : String) : Bool :=
  reprStr tag == name && Lean.toJson tag == Lean.Json.str name

#guard hasName At244Actions.ActionTag_IndT.finish "finish"
#guard hasName GroupedDefault.ActionTag_IndT.act0 "act0"
#guard hasName GroupedDefault.ActionTag_IndT.act127 "act127"
#guard hasName GroupedDefault.ActionTag_IndT.finish "finish"
#guard hasName GroupedNonempty.ActionTag_IndT.act244 "act244"
#guard reprStr (244 : Fin 245) == "244"

-- The same ordinal still supports Fin operations. Only an action tag has a name.
#guard hasName (244 : GroupedDefault.ActionTag_IndT) "finish"
open Veil in
#guard Lean.toJson (244 : Fin 245) == Lean.toJson (244 : Nat)
open Veil in
#guard hasName GroupedDefault.ActionTag_IndT.finish "finish"

-- Exercise the name table past Lean's default elaborator recursion depth.
namespace At512Actions
open Lean Elab Command in
run_cmd do
  let actions := (Array.range 512).map fun i => mkIdent (.mkSimple s!"act{i}")
  for decl in ← Veil.mkIndexedActionTags actions do
    elabCommand decl
end At512Actions

#guard hasName At512Actions.ActionTag_IndT.act511 "act511"
