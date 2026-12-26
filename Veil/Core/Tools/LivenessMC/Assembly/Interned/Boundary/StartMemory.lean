module

public import Boundary
public import Roots
public import CallerMemory
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary
open GenericLace.Native Std.ExtHashMap Lasso Stack Push Roots

variable {σ : Type u} [BEq σ] [Hashable σ]

/-- Initial arena for the first dispatch of a pass. The root array
contains pointers into the status table. Repeated roots are allowed. -/
structure Start (σ : Type u) [BEq σ] [Hashable σ] where
  l : Layout σ
  domain : List σ
  aux : StreettAuxF σ
  roots : List σ
  pass : W
  base : W
  frame : W
  fields : Fields
  spare : Spare

namespace Start

variable (b : Start σ)

def room : Prop := b.frame ≠ b.fields.framesEnd ∧ b.fields.next ≠ b.fields.liveEnd

instance : Decidable b.room := by unfold room; infer_instance

def stop := endAt b.base b.roots.length 8
def selected := choose b.aux b.roots
def advanced := (next b.base (encode b.aux b.l.ptr b.roots)).1

def flags (p : W) (f : Fields) : Mem 64 → Prop :=
  wordAt (p+40) f.framesEnd ⋆ (wordAt (p+48) f.next ⋆ wordAt (p+56) f.liveEnd)

def spareAt : Mem 64 → Prop :=
  if b.room then fieldsAt b.pass b.frame b.fields ⋆ b.spare.atSlots b.fields.next b.frame
  else flags b.pass b.fields

def arrayAt := wordsAt b.base (b.roots.map b.l.ptr)

def payload (R : Mem 64 → Prop) : Mem 64 → Prop :=
  stackAt b.l b.domain b.aux ⋆ (b.arrayAt ⋆ (b.spareAt ⋆ R))

def before (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cursor b.pass b.base b.stop (b.payload R)

/-- The subregion used for a fresh root or a fresh DFS child. -/
def request (R : Mem 64 → Prop) : Mem 64 → Prop :=
  stackAt b.l b.domain b.aux ⋆ (b.spareAt ⋆ R)

def inserted (q : σ) (marks : Std.HashSet Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  let bits := BitVec.ofNat 64 (marksToBitmask marks)
  if b.room then stackAt b.l b.domain (streettPushF b.aux q marks).1 ⋆
    (fieldsAt b.pass b.frame (b.fields.prepare bits).finish ⋆ R)
  else b.request R

def result : W :=
  match b.selected with
  | none => 0
  | some _ => if b.room then 1 else 4

def after (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cursor b.pass b.advanced b.stop <|
    match b.selected with
    | none => b.payload R
    | some q =>
      if b.room then
        stackAt b.l b.domain (streettPushF b.aux q ∅).1 ⋆
          (b.arrayAt ⋆ (fieldsAt b.pass b.frame (b.fields.prepare 0).finish ⋆ R))
      else b.payload R

structure Valid : Prop where
  nd : b.domain.Nodup
  rootsIn : ∀ q ∈ b.roots, q ∈ b.domain
  count : b.roots.length < 2^61
  bound : ∀ (q : σ) (j : Nat), b.aux.liveIndex[q]? = some j → j + 1 < 2^63
  succs : b.aux.liveSuccs.size = b.aux.live.size
  opts : b.aux.liveOpts.size = b.aux.live.size
  small : b.aux.live.size + 1 < 2^63
  frame : b.frame = endAt b.l.dfs b.aux.dstack.size 80
  slot : b.fields.next = endAt b.l.live b.aux.live.size 24
  size : b.fields.liveSize = BitVec.ofNat 64 b.aux.live.size

private theorem readable_aux (p : W) (xs : List σ) (R : Mem 64 → Prop)
    (len : xs.length < 2^61)
    (arr : ∃ F, R = wordsAt p (xs.map b.l.ptr) ⋆ F)
    (tags : ∀ q ∈ xs, ∃ F, R = wordAt (b.l.ptr q) (status b.aux.liveIndex b.aux.dead q) ⋆ F) :
    Readable b.pass (endAt p xs.length 8) R p (encode b.aux b.l.ptr xs) := by
  induction xs generalizing p with
  | nil => simp [encode, Readable, endAt]
  | cons q qs ih =>
    rw [List.length_cons] at len
    obtain ⟨F, arr⟩ := arr
    rw [List.map_cons, wordsAt, sep_assoc] at arr
    rw [show encode b.aux b.l.ptr (q :: qs) =
      (b.l.ptr q, status b.aux.liveIndex b.aux.dead q) :: encode b.aux b.l.ptr qs by rfl, Readable]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, endAt, Ne]
      intro h
      have zero : BitVec.ofNat 64 (qs.length + 1) * 8 = 0 := by
        have eq := congrArg (· - p) h
        rw [BitVec.add_comm p, BitVec.add_sub_cancel, BitVec.sub_self] at eq
        exact eq.symm
      have := congrArg BitVec.toNat zero
      change ((qs.length + 1) % (2^64) * 8) % (2^64) = 0 at this
      omega
    · intro m h
      rw [cursor, arr, sep_comm_l _ (wordAt p _), sep_comm_l _ (wordAt p _)] at h
      exact ⟨_, h⟩
    · intro m h
      obtain ⟨_, eq⟩ := tags q (by simp)
      rw [cursor, eq, sep_comm_l _ (wordAt (b.l.ptr q) _),
        sep_comm_l _ (wordAt (b.l.ptr q) _)] at h
      exact ⟨_, h⟩
    · rw [List.length_cons, endAt_succ]
      apply ih _ (by omega)
      · rw [sep_comm_l] at arr
        exact ⟨_, arr⟩
      · exact fun x hx => tags x (by simp [hx])

theorem readable (v : b.Valid) (R : Mem 64 → Prop) :
    Readable b.pass b.stop (b.payload R) b.base (encode b.aux b.l.ptr b.roots) := by
  apply b.readable_aux _ _ _ v.count
  · rw [payload, arrayAt, sep_comm_l]
    exact ⟨_, rfl⟩
  · intro q hq
    obtain ⟨F, eq, _⟩ := Stack.focus (f := status b.aux.liveIndex b.aux.dead)
      (g := status b.aux.liveIndex b.aux.dead) v.nd (v.rootsIn q hq) b.l.ptr (fun _ _ => rfl)
    rw [payload, stackAt, eq, sep_assoc, sep_assoc, sep_assoc, sep_comm_l _ (wordAt (b.l.ptr q) _),
      sep_comm_l _ (wordAt (b.l.ptr q) _)]
    exact ⟨_, rfl⟩

theorem selected_fresh (v : b.Valid) (q : σ) (h : b.selected = some q) :
    q ∈ b.domain ∧ liveStatusOfP b.aux.liveIndex b.aux.dead q = .unknown := by
  have inside := v.rootsIn
  unfold selected at h
  generalize b.roots = roots at h inside
  induction roots with
  | nil => simp [choose] at h
  | cons x xs ih =>
    rw [choose] at h
    cases hs : liveStatusOfP b.aux.liveIndex b.aux.dead x <;> rw [hs] at h
    · exact ih h (fun y hy => inside y (by simp [hy]))
    · exact ih h (fun y hy => inside y (by simp [hy]))
    · cases h; exact ⟨inside q (by simp), hs⟩

end Start
end GenericLasso.Interned.Boundary
