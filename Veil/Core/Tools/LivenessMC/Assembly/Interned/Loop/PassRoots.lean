module

public import PassAppend
public import RootList
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

/-! Claim a root, skipping all already known keys, or read the count of
discovered vertices on exhaustion of the input. The prefix of the root
array becomes part of the frame on the next iteration. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Push Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} {μ : Type x} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a : StreettAuxF σ} {bits : List W} {roots : List σ} {base : W}
    {x : SpareFrame} {y : SpareLive}

def unread (base : W) (roots : List σ) : Region :=
  Roots.cursor c.pass base (endAt base roots.length 8) (wordsAt base (roots.map c.ptr))

theorem prepare (old : W) (R : Region) :
    c.lease a [] bits old (c.unread base roots ⋆ R) x y =
      (c.start a bits.length x y roots base).before (c.keep a [] bits old R) := by
  simp only [lease,Start.before,Start.payload,Start.request,Start.arrayAt,Start.stop,start,keep,
    Roots.cursor,unread,l]
  ac_rfl

variable [Inhabited σ]

theorem counted (h : Invariant c.d c.cs a [] bits) (old : W) (R : Region) :
    let b := c.start a bits.length x y roots base
    b.selected = none →
    ∃ tail, b.after (c.keep a [] bits old R) =
      wordAt (c.pass+152) (.ofNat 64 (c.prior + (a.live.size+a.dead.size))) ⋆ (R ⋆ tail) := by
  intro b none'
  have room : b.room := c.room h x y roots base
  rw [Start.after,none']
  simp only [Start.payload,Start.spareAt,ite_eq_left room]
  simp only [Roots.cursor,Push.fieldsAt,cells,keep,
    b,start,fields,sep_assoc]
  repeat rw [sep_comm_l _ (wordAt (c.pass+152) _)]
  rw [sep_comm _ R]
  repeat rw [sep_comm_l _ R]
  exact ⟨_,sep_comm_l _ _ _⟩

theorem next_root (h : Invariant c.d c.cs a [] bits) (old : W) (R : Region) (q : σ) :
    let b := c.start a bits.length x y roots base
    let T := c.unread b.advanced b.rest ⋆ (b.past ⋆ R)
    b.Valid → b.selected = some q →
    b.after (c.keep a [] bits old R) = c.request q b.frame a.live.size bits.length ⋆
      c.preserved a [] bits old T q ∅ := by
  intro b T v found
  have room : b.room := c.room h x y roots base
  rw [b.after_eq_resumed v,Start.resumed,found]
  have put : c.issued a [] bits old T q ∅ =
      c.request q b.frame a.live.size bits.length ⋆ c.preserved a [] bits old T q ∅ :=
    c.handoff h old T q ∅
  rw [←put]
  dsimp only [Start.inserted]
  rw [ite_eq_left room]
  simp only [issued,keep,T,unread,Roots.cursor,b,start,l,fields,Fields.prepare,Fields.finish]
  ac_rfl

variable [LawfulBEq σ] [LawfulHashable σ]

theorem skip (expand : μ → σ → Expansion σ × μ) (m : μ)
    (b : Start σ) (a : StreettAuxF σ) (aux : b.aux = a) :
    c.run expand b.roots m a [] =
      match b.selected with
      | none => some (none,a,m)
      | some q => c.run expand b.rest (expand m q).2 (streettPushF a q ∅).1
          [newFrame q a.live.size ∅ (expand m q).1] := by
  subst a
  rw [run_nil, Arena.roots,b.continuation]
  cases b.selected with
  | none => rfl
  | some q =>
    dsimp only
    have eq : dfsFromRootM (streettOpsP c.cs c.committed) (fun _ => #[])
        (fun _ _ => Std.HashSet.emptyWithCapacity 0) expand m b.aux q =
        c.tree expand (expand m q).2 (streettPushF b.aux q ∅).1
          [newFrame q b.aux.live.size ∅ (expand m q).1] := by
      simp only [newFrame, show marksToBitmask (∅ : Std.HashSet Nat) = 0 by simp [marksToBitmask]]
      rfl
    rw [eq,run]
    cases c.tree expand (expand m q).2 (streettPushF b.aux q ∅).1
        [newFrame q b.aux.live.size ∅ (expand m q).1] with
    | none => rfl
    | some ans => rcases ans with ⟨hit,b,u⟩; cases hit <;> rfl

end GenericLasso.Interned.Loop.Arena
