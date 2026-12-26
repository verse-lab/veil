module

public import StartMemory
public import Restore
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Std.ExtHashMap Stack Push Flush

variable {σ : Type u} [BEq σ] [Hashable σ]

/-- Memory touched when a pending or nonaccepting SCC is released.
The saved cursors point to the beginning of that component's rows. -/
structure Pending (σ : Type u) [BEq σ] [Hashable σ] where
  l : Layout σ
  domain : List σ
  aux : StreettAuxF σ
  pos : Nat
  pass : W
  frame : W
  current : Cursors
  saved : Cursors

namespace Pending

variable (b : Pending σ)

structure Valid : Prop where
  nd : b.domain.Nodup
  covers : b.aux.live.toList ⊆ b.domain
  bound : b.pos ≤ b.aux.live.size
  small : b.aux.live.size * 24 < 2 ^ 64
  succs : b.aux.liveSuccs.size = b.aux.live.size
  opts : b.aux.liveOpts.size = b.aux.live.size

def top := if b.frame = b.l.dfs then b.frame else b.frame - 80

def before (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let next := endAt b.l.live b.aux.live.size 24
  let stop := endAt b.l.live b.pos 24
  let count := BitVec.ofNat 64 b.aux.live.size
  let height := BitVec.ofNat 64 b.pos
  liveBefore b.l b.domain b.aux ⋆ (limits b.pass b.frame next stop ⋆
    (cursorsAt b.pass b.frame b.l.dfs count height b.current b.saved ⋆ R))

def after (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let stop := endAt b.l.live b.pos 24
  let height := BitVec.ofNat 64 b.pos
  liveAfter b.l b.domain b.aux b.pos ⋆ (limits b.pass b.frame stop stop ⋆
    (cursorsAt b.pass b.frame b.l.dfs height height b.saved b.saved ⋆ R))

end Pending
end GenericLasso.Interned.Boundary
