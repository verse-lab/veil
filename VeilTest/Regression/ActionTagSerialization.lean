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

-- The wide tag is an ordinary enum, including beyond the runtime limit
-- for payload constructors. Check both the ordinal and the rendered name.
@[expose] public section
namespace At512Actions
open Lean Elab Command in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
run_cmd do
  let acts := (Array.range 512).map fun i => mkIdent (.mkSimple s!"act{i}")
  for decl in ← Veil.mkEnumConcreteType Veil.actionTagType acts (axiomatize := false) do
    elabCommand decl

#guard hasName ActionTag_IndT.act511 "act511"
#guard ActionTag_IndT.act511.ctorIdx == 511
end At512Actions
