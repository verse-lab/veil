module

@[expose] public section

namespace GenericLace.Native

abbrev W := BitVec 64
abbrev Rows := W → Option (List W)

structure Fifo where
  seen : List W
  queue : List W

def Fifo.add (s : Fifo) (k : W) : Fifo :=
  if k ∈ s.seen then s else ⟨k :: s.seen, s.queue ++ [k]⟩

/-- Sequential Lace prepends each first representative during initialization.
Successors discovered during the search are instead appended by 'add'. -/
def Fifo.seed (s : Fifo) (k : W) : Fifo :=
  if k ∈ s.seen then s else ⟨k :: s.seen, k :: s.queue⟩

def start (roots : List W) : Fifo := roots.foldl Fifo.seed ⟨[], []⟩

/-- Zero means out of fuel, one requests replay on violation, and two
plus the number of discoveries records a completed safe search. -/
def search (rows : Rows) : Nat → Fifo → Nat
  | 0, _ => 0
  | _ + 1, ⟨seen, []⟩ => seen.length + 2
  | fuel + 1, ⟨seen, key :: rest⟩ =>
    match rows key with
    | none => 1
    | some children => search rows fuel (children.foldl Fifo.add ⟨seen, rest⟩)

end GenericLace.Native
