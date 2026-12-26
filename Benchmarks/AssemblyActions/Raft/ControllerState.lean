module

public import ControllerFlow

@[expose] public section

namespace RaftController
open GenericLace.Native

inductive Args (r c : W) (m : Mem 64) : List Expr → List W → Prop
  | nil : Args r c m [] []
  | cons {x xs v vs} (value : Eval r c m x v) (rest : Args r c m xs vs) :
      Args r c m (x::xs) (v::vs)

/-- A forward copy reads and writes in increasing address order. -/
inductive Copy : W → W → Nat → Mem 64 → Mem 64 → Prop
  | stop {d s m} : Copy d s 0 m m
  | next {d s n m x y t} (src : Cell s x m) (dst : Cell d y m)
      (rest : Copy (d+8) (s+8) n (write m d x) t) :
      Copy d s (n+1) m t

/-- Return values written to the named local slots, in ABI order. -/
inductive Save (c : W) : ReturnSlots → List W → Mem 64 → Mem 64 → Prop
  | none {m} : Save c .none [] m m
  | one {m i x old} (room : Cell (c+word i) old m) :
      Save c (.one i) [x] m (write m (c+word i) x)
  | two {m i j x y old old'} (first : Cell (c+word i) old m)
      (second : Cell (c+word j) old' (write m (c+word i) x)) :
      Save c (.two i j) [x,y] m (write (write m (c+word i) x) (c+word j) y)

/-- The scratch allocator saves the current pointer and advances it by
    the size of the new region, then compares it to the exclusive end. -/
inductive Allocation (r c : W) (dst free limit : Nat) (words : Expr) :
    Mem 64 → Bool → Mem 64 → Prop
  | alloc {m old d n lim}
      (next : Cell (c+word free) d m) (space : Cell (c+word dst) old m)
      (count : Eval r c (write m (c+word dst) d) words n)
      (writable : Cell (c+word free) d (write m (c+word dst) d))
      (last : Cell (c+word limit) lim
        (write (write m (c+word dst) d) (c+word free) (d+(n <<< 3))))
      (written : Cell (c+word free) (d+(n <<< 3))
        (write (write m (c+word dst) d) (c+word free) (d+(n <<< 3)))) :
      Allocation r c dst free limit words m (lim - (d+(n <<< 3))).msb
        (write (write m (c+word dst) d) (c+word free) (d+(n <<< 3)))

/-- Append a pointer and a length to the vector passed to raft_gather. -/
inductive Span (r c : W) (cursor total : Nat) (start words : Expr) :
    Mem 64 → Mem 64 → Prop
  | append {m d p n t old old'}
      (values : Args r c m [.slot cursor,start,words] [d,p,n])
      (first : Cell d old m) (second : Cell (d+8) old' (write m d p))
      (atCursor : Cell (c+word cursor) d (write (write m d p) (d+8) n))
      (atTotal : Cell (c+word total) t
        (write (write (write m d p) (d+8) n) (c+word cursor) (d+16))) :
      Span r c cursor total start words m
        (write (write (write (write m d p) (d+8) n) (c+word cursor) (d+16)) (c+word total) (t+n))

end RaftController
