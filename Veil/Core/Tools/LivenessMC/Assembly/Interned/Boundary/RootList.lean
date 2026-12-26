module

public import StartMemory
public import Slices
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

/-! The root cursor is a continuation of Lasso's ordered list of roots.
Repeated vertices need no special treatment. -/

@[expose] public section
namespace GenericLasso.Interned.Boundary
open GenericLace.Native Lasso Lasso.InternNat Stack Roots Std.ExtHashMap

variable {σ : Type u} {L : Type w} {μ : Type x} [BEq σ] [Hashable σ]

def consumed (a : StreettAuxF σ) : List σ → Nat
  | [] => 0
  | q :: qs =>
    match liveStatusOfP a.liveIndex a.dead q with
    | .unknown => 1
    | _ => consumed a qs + 1

private theorem next_eq (a : StreettAuxF σ) (ptr : σ → W) (roots : List σ)
    (bound : ∀ (q : σ) (j : Nat), a.liveIndex[q]? = some j → j + 1 < 2 ^ 63) (p : W) :
    (next p (encode a ptr roots)).1 = endAt p (consumed a roots) 8 ∧
    consumed a roots ≤ roots.length := by
  induction roots generalizing p with
  | nil => simp [next, encode, consumed, endAt]
  | cons q qs ih =>
    obtain ⟨step, len⟩ := ih (p+8)
    rw [consumed, encode, List.map_cons, next, Stack.status, liveStatusOfP, List.length_cons]
    cases h : a.liveIndex[q]? with
    | none =>
      cases a.dead.contains q
      · simp [endAt]
      · simp only [show (-1 : W) ≠ 0 by decide, ite_true, ite_false, endAt_succ]
        exact ⟨step, Nat.succ_le_succ len⟩
    | some j =>
      have nz : BitVec.ofNat 64 j + 1 ≠ 0 := by
        have := bound q j h
        simp [← BitVec.toNat_inj, BitVec.toNat_add]
        omega
      simp only [ite_eq_right nz, endAt_succ]
      exact ⟨step, Nat.succ_le_succ len⟩

namespace Start

variable (b : Start σ)

def rest := b.roots.drop (consumed b.aux b.roots)

def past := wordsAt b.base ((b.roots.take (consumed b.aux b.roots)).map b.l.ptr)

theorem split_roots (v : b.Valid) :
    b.arrayAt = b.past ⋆ wordsAt b.advanced (b.rest.map b.l.ptr) ∧
    b.stop = endAt b.advanced b.rest.length 8 := by
  obtain ⟨pc, len⟩ := next_eq b.aux b.l.ptr b.roots v.bound b.base
  change b.advanced = _ at pc
  rw [pc]
  constructor
  · rw [arrayAt, past, rest, List.map_take, List.map_drop]
    exact Slices.words_split _ _ _ (by simpa using len)
  · rw [stop, rest, List.length_drop]
    simp only [endAt, BitVec.add_assoc, ← BitVec.add_mul, ← BitVec.ofNat_add,
      Nat.add_sub_of_le len]

def resumed (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let unread := wordsAt b.advanced (b.rest.map b.l.ptr)
  cursor b.pass b.advanced (endAt b.advanced b.rest.length 8)
    ((b.past ⋆ unread) ⋆ match b.selected with
      | none => b.request R
      | some q => b.inserted q ∅ R)

theorem after_eq_resumed (v : b.Valid) (R : Mem 64 → Prop) : b.after R = b.resumed R := by
  obtain ⟨mem, stop⟩ := b.split_roots v
  rw [after, resumed, ← mem, ← stop]
  cases b.selected with
  | none => rw [payload, request, sep_comm_l]
  | some q =>
    dsimp only [inserted]
    split
    · rw [show marksToBitmask (∅ : Std.HashSet Nat) = 0 by simp [marksToBitmask], sep_comm_l]; rfl
    · rw [payload, request, sep_comm_l]

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

/-- At the next unknown root the caller invokes the same expansion
function, with the original threaded table, then uses the unconsumed
suffix if that DFS tree has no witness. -/
theorem continuation (cs : CompiledSpec σ L) (cr : Nat)
    (succs : σ → Array σ) (edgeMarks : σ → σ → Std.HashSet Nat)
    (expand : μ → σ → Expansion σ × μ) (m : μ) :
    let ops := streettOpsP cs cr
    let go := genericDFSGoM ops succs edgeMarks expand
    go b.roots m b.aux =
      match b.selected with
      | none => some (none,b.aux,m)
      | some q =>
        match dfsFromRootM ops succs edgeMarks expand m b.aux q with
        | some (none,a',m') => go b.rest m' a'
        | result => result := by
  dsimp only [rest, selected]
  induction b.roots with
  | nil => rfl
  | cons q qs ih =>
    rw [genericDFSGoM, choose, consumed]
    rw [show (streettOpsP cs cr).getStatus b.aux q = liveStatusOfP b.aux.liveIndex b.aux.dead q from rfl]
    cases liveStatusOfP b.aux.liveIndex b.aux.dead q with
    | unknown =>
      dsimp only
      cases dfsFromRootM (streettOpsP cs cr) succs edgeMarks expand m b.aux q with
      | none => rfl
      | some r => rcases r with ⟨hit, a, t⟩; cases hit <;> rfl
    | dead | live => exact ih

end Start
end GenericLasso.Interned.Boundary
