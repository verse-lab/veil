module

public import Std

/-! The shared control flow of the interned Lasso DFS. A handler
retains the stack, the Streett state, and the intern table across requests.
The caller starts with request 0. -/

@[expose] public section

namespace GenericLasso.Interned

abbrev Handler (S : Type) := S → UInt64 → S × UInt64
abbrev Loop := {S : Type} → Handler S → S → UInt64 → Option (S × UInt64)

/-- 0 inspects the top frame. 1 reads an edge and looks up its target.
2 updates a live target, 3 pushes an unknown target, and 4 pops a frame.
5 terminates an exhausted search and 6 reports a witness. -/
def dispatch (request answer : UInt64) : UInt64 :=
  if request = 0 then if answer = 0 then 5 else if answer = 1 then 1 else 4
  else if request = 1 then if answer = 0 then 0 else if answer = 1 then 2 else 3
  else if request = 3 then 0
  else if answer = 0 then 0 else 6

def run {S : Type} (op : Handler S) (s : S) (request : UInt64) : Option (S × UInt64) :=
  if request = 5 then some (s, 0)
  else if request = 6 then some (s, 1)
  else
    let (s', answer) := op s request
    run op s' (dispatch request answer)
partial_fixpoint

end GenericLasso.Interned
