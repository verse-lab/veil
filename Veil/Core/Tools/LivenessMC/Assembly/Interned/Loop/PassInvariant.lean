module

public import PassBuffer
import all ParentMemory
import all Recorded
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFast

/-! The reference state and its eagerly stored successor rows agree at
each iteration. Thread the precise mask sequence through the transitions.
A successful retirement stops immediately, so no frame invariant is
required for the witness state. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Scan

variable {σ : Type u} {L : Type w} {d : Space σ} {cs : CompiledSpec σ L}
    {stack : Frames σ} {f : Frame σ Nat} {bits : List W}

private theorem set_last {α : Type u} (xs : Array α) (x y : α) :
    (xs.push x).setIfInBounds xs.size y = xs.push y := by
  apply Array.ext
  · simp
  intro i h k
  rw [Array.getElem_setIfInBounds (by simpa using h)]
  by_cases eq : i = xs.size
  · subst i
    simp
  have lt : i < xs.size := by rw [Array.size_push] at k; omega
  rw [Array.getElem_push_lt lt,Array.getElem_push_lt lt]
  simp [Ne.symm eq]

variable [BEq σ] [Hashable σ] {a : StreettAuxF σ}

theorem set_stack (a : StreettAuxF σ) (stack : Frames σ) (ds : Array (Nat × Nat)) :
    Recorded.materialize {a with dstack := ds} stack =
      {Recorded.materialize a stack with dstack := ds} := by
  induction stack with
  | nil => rfl
  | cons f fs ih => rw [Recorded.materialize, ih];rfl

theorem bump_stack (a : StreettAuxF σ) (f : Frame σ Nat) (stack : Frames σ) :
    Recorded.materialize a (advance f::stack) = Recorded.materialize a (f::stack) := rfl

theorem parent_stack (a : StreettAuxF σ) (f : Frame σ Nat) (stack : Frames σ)
    (earlier : ∀ g ∈ stack, g.val.pos < f.val.pos) (l k : W) :
    Recorded.materialize (Parent.pop a f l k) stack =
      { Recorded.materialize a (f::stack) with dstack := a.dstack.pop.pop.push (l.toNat,k.toNat) } :=
  Parent.commit a f stack earlier _

def dropped (a : StreettAuxF σ) (pos : Nat) (ps : Array (Candidate σ)) : StreettAuxF σ :=
  let r := liveFlush a.live a.liveIndex a.dead pos
  {a with
    live := r.1, liveIndex := r.2.1, dead := r.2.2, dstack := a.dstack.pop
    liveSuccs := a.liveSuccs.shrink pos, liveOpts := a.liveOpts.shrink pos, pending := ps}

theorem retire_stack (a : StreettAuxF σ) (f : Frame σ Nat) (stack : Frames σ)
    (earlier : ∀ g ∈ stack, g.val.pos < f.val.pos) (ps : Array (Candidate σ)) :
    Recorded.materialize (History.retire a f ps) stack =
      dropped (Recorded.materialize a (f :: stack)) f.val.pos ps := by
  induction stack with
  | nil => rfl
  | cons g stack ih =>
    have lt := earlier g List.mem_cons_self
    rw [Recorded.materialize, ih (fun j hj => earlier j (List.mem_cons_of_mem _ hj))]
    simp only [dropped,Recorded.materialize, Recorded.row,
      Array.setIfInBounds_comm g.val.succ f.val.succ (Nat.ne_of_lt lt),
      Array.setIfInBounds_comm g.val.succOpts f.val.succOpts (Nat.ne_of_lt lt),
      Recorded.shrink_row _ _ lt]

def extended (a : StreettAuxF σ) (q : σ) (marks : Std.HashSet Nat) (out : Expansion σ) :=
  {(streettPushF a q marks).1 with
    liveSuccs := a.liveSuccs.push out.val.1
    liveOpts := a.liveOpts.push out.val.2.2}

variable [Inhabited σ]

structure Invariant (d : Space σ) (cs : CompiledSpec σ L) (a : StreettAuxF σ)
    (stack : Frames σ) (bits : List W) : Prop where
  history : History d cs a stack
  aligned : Aligned d (Recorded.materialize a stack).liveSuccs
    (Recorded.materialize a stack).liveOpts bits stack

namespace Invariant

theorem init (d : Space σ) (cs : CompiledSpec σ L) :
    Invariant d cs streettInitAuxF [] [] := by
  refine ⟨History.init _ _, rfl,?_, Nat.zero_le _, by simp⟩
  simp [Recorded.materialize,streettInitAuxF,buffer]

theorem bump (h : Invariant d cs a (f::stack) bits) (idx : f.val.idx < f.val.succ.size) :
    Invariant d cs a (advance f::stack) bits :=
  ⟨h.history.bump idx,h.aligned.advance⟩

theorem replace (h : Invariant d cs a (f::stack) bits)
    {low mask : Nat} (top : a.dstack.back? = some (low,mask)) (l k : W) (down : l.toNat ≤ low) :
    Invariant d cs {a with dstack := a.dstack.pop.push (l.toNat,k.toNat)} (f::stack) bits := by
  refine ⟨h.history.replace top l k down,?_⟩
  rw [set_stack]
  exact h.aligned

theorem parent {g : Frame σ Nat} (h : Invariant d cs a (f::g::stack) bits)
    {low mask : Nat} (parent : a.dstack.pop.back? = some (low,mask))
    (l k : W) (down : l.toNat ≤ low) :
    Invariant d cs (Parent.pop a f l k) (g::stack) bits := by
  refine ⟨h.history.parent parent l k down,?_⟩
  rw [parent_stack _ _ _ h.history.earlier]
  exact h.aligned.tail

theorem size (h : Invariant d cs a stack bits) :
    (Recorded.materialize a stack).liveSuccs.size = a.live.size :=
  (Recorded.preserved a _).2.2.2.2.1.trans h.history.sizes.1

theorem extent (h : Invariant d cs a stack bits) :
    bits.length + d.degree ≤ (d.limit + 1) * d.degree := by
  have le := h.aligned.allocation
  rw [h.size] at le
  have := h.history.budget
  have := d.room
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.le_trans le (Nat.mul_le_mul_right _ (by omega))) (Nat.le_refl _)

theorem push_stack (h : Invariant d cs a stack bits)
    (q : σ) (marks : Std.HashSet Nat) (out : Expansion σ) :
    Recorded.materialize (streettPushF a q marks).1 (newFrame q a.live.size marks out::stack) =
      extended (Recorded.materialize a stack) q marks out := by
  have push := congrArg Prod.fst (Recorded.push a stack q marks h.history.sizes.1 h.history.sizes.2
    (fun _ hf => h.history.pos hf))
  dsimp only at push
  have ss := h.size
  have os := h.aligned.size.trans ss
  rw [Recorded.materialize,← push]
  simp only [Recorded.row, newFrame, extended,streettPushF]
  rw [show ((Recorded.materialize a stack).liveSuccs.push #[]).setIfInBounds a.live.size out.val.1 =
      (Recorded.materialize a stack).liveSuccs.push out.val.1 by rw [← ss,set_last],
    show ((Recorded.materialize a stack).liveOpts.push #[]).setIfInBounds a.live.size out.val.2.2 =
      (Recorded.materialize a stack).liveOpts.push out.val.2.2 by rw [← os,set_last]]

variable [LawfulBEq σ] [LawfulHashable σ]
theorem push (h : Invariant d cs a stack bits) {q : σ} (hq : q ∈ d.keys)
    (fresh : liveStatusOfP a.liveIndex a.dead q = .unknown)
    (marks : Std.HashSet Nat) (fit : marksToBitmask marks < 2^64)
    (out : Expansion σ) (valid : Legal d cs out.val) :
    let fr := newFrame q a.live.size marks out
    Invariant d cs (streettPushF a q marks).1 (fr::stack) (bits ++ masks fr) := by
  dsimp only
  refine ⟨h.history.push hq fresh marks fit out valid,?_⟩
  have align := h.aligned.extend q marks out valid.size
  rw [h.size] at align
  rw [h.push_stack]
  exact align

theorem pop (h : Invariant d cs a (f::stack) bits) (pending : Array (Candidate σ)) :
    let b := Recorded.materialize a (f::stack)
    Invariant d cs (History.retire a f pending) stack
      (bits.take (offset b.liveSuccs b.liveOpts f.val.pos)) := by
  refine ⟨h.history.pop pending, ?_⟩
  rw [retire_stack _ _ _ h.history.earlier]
  exact h.aligned.shrink h.history.earlier

end Invariant
end GenericLasso.Interned.Loop
