module

public import Protocol

/-!
Interface to the packed accepting-cycle monitor. The only model operation
is to compute one outgoing edge of a product vertex. The monitor owns
all cycle detection, remember/skip choices and acceptance bookkeeping.
-/

@[expose] public section

namespace GenericLasso.Packed
open GenericLace.Native

/-- An edge contains the target vertex offset (bits 3–14) and the mask
of required acceptance marks missing on the edge (bits 27–30).
Return zero after the last edge. -/
abbrev Edges := W → W → W

def current (k : W) : W := k &&& 32760

/-- Saved vertex with outstanding marks above it. This equals the
current vertex exactly on a closed walk covering all required marks. -/
def saved (k : W) : W := (k >>> 15) <<< 3

def cursor (k i : W) : W := if saved k = 0 then i >>> 1 else i

def update (k i e : W) : W :=
  if e = 0 then 0
  else if saved k = 0 then
    if i &&& 1 = 0 then current e else (k <<< 12) ||| e
  else (k ||| 32760) &&& (e ||| 134184960)

def query (edges : Edges) (k i : W) : W :=
  if saved k = current k then 1 else update k i (edges (current k) (cursor k i))

end GenericLasso.Packed
