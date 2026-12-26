module

public import ResumeMemory
import all Lasso.SCC.LiveStack
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Std.ExtHashMap Stack Push Flush Roots

variable {σ : Type u} [BEq σ] [Hashable σ]

/-- At the end of a DFS tree, the next root reuses the first live slot
and the bottom frame. These fields are the words that a flush leaves
untouched, including the cursor into the remaining roots. -/
structure Restart (σ : Type u) [BEq σ] [Hashable σ] extends Pending σ where
  roots : List σ
  base : W
  framesEnd : W
  liveEnd : W
  explored : W
  low : W
  mask : W
  cursor : W
  size : W
  incoming : W

namespace Restart

variable (b : Restart σ)

structure Valid : Prop where
  pending : b.toPending.Valid
  first : b.frame = b.l.dfs
  zero : b.pos = 0
  lastFrame : b.aux.dstack.size = 1
  nonempty : 0 < b.aux.live.size
  frames : b.frame ≠ b.framesEnd
  live : b.l.live ≠ b.liveEnd
  rootsIn : ∀ q ∈ b.roots, q ∈ b.domain
  count : b.roots.length < 2 ^ 61
  bound : ∀ (q : σ) (j : Nat), b.aux.liveIndex[q]? = some j → j + 1 < 2^63

def kept (R : Mem 64 → Prop) : Mem 64 → Prop :=
  wordAt (b.pass + 40) b.framesEnd ⋆ (wordAt (b.pass + 56) b.liveEnd ⋆
    (wordAt (b.pass + 152) b.explored ⋆ (dfsSlot b.frame b.low b.mask ⋆
    (wordAt (b.frame + 16) b.cursor ⋆ (wordAt (b.frame + 24) b.size ⋆
    (wordAt (b.frame + 56) b.incoming ⋆
      Roots.cursor b.pass b.base (endAt b.base b.roots.length 8)
        (wordsAt b.base (b.roots.map b.l.ptr) ⋆ R)))))))

def before (R : Mem 64 → Prop) := b.toPending.before (b.kept R)

def released : StreettAuxF σ :=
  let out := liveFlush b.aux.live b.aux.liveIndex b.aux.dead 0
  { b.aux with
    live := out.1, liveIndex := out.2.1, dead := out.2.2, dstack := b.aux.dstack.pop,
    liveSuccs := b.aux.liveSuccs.shrink 0, liveOpts := b.aux.liveOpts.shrink 0 }

def fields : Fields :=
  ⟨b.framesEnd, b.l.live, b.liveEnd, 0,
    b.saved.edges, b.saved.marks, b.saved.capacity, b.explored,
    b.cursor, b.size, b.saved.edges, b.saved.marks, b.l.live, b.incoming, 0, b.saved.capacity⟩

def start (v : Spare) : Start σ :=
  ⟨b.l, b.domain, b.released, b.roots, b.pass, b.base, b.frame, b.fields, v⟩

def result : W := match choose b.released b.roots with
  | none => 0
  | some _ => 1

/-- Only the first live slot is reused. Keep all other rows separate. -/
def remainder (R : Mem 64 → Prop) : Mem 64 → Prop :=
  liveAt b.l (b.l.live + 24) (rows b.aux).tail ⋆ (wordAt (b.pass + 24) b.l.dfs ⋆ R)

def old (v : Spare) : Prop :=
  ∃ q ss os rest, rows b.aux = (q,ss,os) :: rest ∧ b.l.retained q ss os v.succs ∧
    v.state = b.l.ptr q ∧ v.opts = BitVec.ofNat 64 ss.size ∧ v.low = b.low ∧ v.mask = b.mask

def after (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ v, b.old v ∧ (b.start v).after (b.remainder R) m

private theorem empty : b.released.live.size = 0 :=
  liveFlush_size 0 _ _ _ (Nat.zero_le _)

theorem room (h : b.Valid) (v : Spare) : (b.start v).room := ⟨h.frames, h.live⟩

theorem answer (h : b.Valid) (v : Spare) : (b.start v).result = b.result := by
  rw [Start.result, result]
  simp only [ite_eq_left (b.room h v)]
  rfl

variable [LawfulBEq σ] [LawfulHashable σ]

private theorem surviving (live : Array σ) (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ)
    (q : σ) (j : Nat) :
    (liveFlush live idx dead 0).2.1[q]? = some j → idx[q]? = some j := by
  induction live, idx, dead using liveFlush.induct (pos := 0) with
  | case1 live idx dead h e => simp [liveFlush, h, e]
  | case2 live idx dead h v e ih =>
    rw [liveFlush, ite_eq_left h, e]
    intro hit
    have := ih hit
    simp [Std.HashMap.getElem?_erase] at this
    exact this.2
  | case3 live idx dead h => simp [liveFlush, h]

theorem valid (h : b.Valid) (v : Spare) : (b.start v).Valid := by
  refine ⟨h.pending.nd, h.rootsIn, h.count, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q j hit
    exact h.bound q j (surviving b.aux.live b.aux.liveIndex b.aux.dead q j hit)
  all_goals simp only [start, b.empty]
  all_goals simp [released, fields, h.lastFrame, endAt, h.first]

omit [LawfulBEq σ] [LawfulHashable σ] in
private theorem recover (h : b.Valid) (F : Mem 64 → Prop) (m : Mem 64)
    (src : (liveAt b.l b.l.live (rows b.aux) ⋆ F) m) :
    ∃ v, b.old v ∧ ((liveSlot b.l.live v.state v.succs v.opts ⋆
      liveAt b.l (b.l.live + 24) (rows b.aux).tail) ⋆ F) m := by
  have nonempty : 0 < (rows b.aux).length := by
    simpa [rows, h.pending.succs, h.pending.opts] using h.nonempty
  cases eq : rows b.aux with
  | nil => simp [eq] at nonempty
  | cons row rest =>
    obtain ⟨q, ss, os⟩ := row
    rw [eq, liveAt, sep_assoc] at src
    obtain ⟨x, y, joined, disjoint, ⟨e, represented, slot⟩, tail⟩ := src
    refine ⟨⟨b.l.ptr q, e, .ofNat 64 ss.size, b.low, b.mask⟩,
      ⟨q, ss, os, rest, eq, represented, rfl, rfl, rfl, rfl⟩, ?_⟩
    rw [sep_assoc]
    exact ⟨x, y, joined, disjoint, slot, tail⟩

set_option maxHeartbeats 3000000 in
omit [LawfulBEq σ] [LawfulHashable σ] in
theorem reuse (h : b.Valid) (R : Mem 64 → Prop) {m : Mem 64}
    (mem : b.toPending.after (b.kept R) m) :
    ∃ v, b.old v ∧ (b.start v).before (b.remainder R) m := by
  have zero : endAt b.l.live 0 24 = b.l.live := by simp [endAt]
  rw [Pending.after, h.zero, liveAfter, zero, List.drop_zero, sep_assoc, sep_comm_l] at mem
  obtain ⟨v, old, mem⟩ := b.recover h _ _ mem
  refine ⟨v, old, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, low, mask⟩ := old
  have noFrames : b.released.dstack.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [released, h.lastFrame]
  have noRows : remaining b.aux 0 = rows b.released := rfl
  have room := b.room h v
  rw [Start.before, Start.payload, Start.spareAt, ite_eq_left room]
  simp only [start, Start.stop, Start.arrayAt, stackAt, noFrames, dfsAt, sep_emp]
  rw [noRows, region] at mem
  refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P m) ?_) mem
  simp only [remainder, fieldsAt, cells, fields, Spare.atSlots, low, mask,
    kept, Roots.cursor, limits, cursorsAt, copyAt, released,
    show BitVec.ofNat 64 0 = 0 by rfl, sep_emp]
  ac_rfl

end Restart
end GenericLasso.Interned.Boundary
