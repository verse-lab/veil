module

public import Veil

open scoped Veil in
open Lean in
local macro "payload_actions" count:num "of" ty:term : command => do
  let cmds ← (Array.range count.getNat).mapM fun i => do
    let name := mkIdent (.mkSimple s!"act{i}")
    `(command| action $name:ident (_arg : $ty) { require false })
  return ⟨mkNullNode (cmds.map (·.raw))⟩

veil module GroupedDefault
type node
individual done : Bool
after_init { done := false }
-- Even with an inhabited node sort, the first group cannot supply a label.
payload_actions 243 of (Fin 0)
action choose (_n : node) { done := true }
action finish { done := true }

invariant true
#gen_spec

-- Like Lean's deriving handler, prefer a witness requiring no sort instances.
example (node : Type) : (default : Label node) = Label.finish := rfl
end GroupedDefault

veil module GroupedNonempty
type node
param capacity : Nat
individual done : Bool
after_init { done := false }
payload_actions 245 of node

invariant true
#gen_spec

example (node : Type) [Nonempty node] (capacity : Nat) : Nonempty (Label node capacity) := inferInstance
example (node : Type) [Inhabited node] (capacity : Nat) :
    (default : Label node capacity) = Label.act0 default := rfl
end GroupedNonempty
