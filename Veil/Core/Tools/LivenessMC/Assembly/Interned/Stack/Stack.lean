module

public import Driver
public import Lasso.SCC.StreettPruneFastP
import all Lasso.SCC.StreettPruneFastP
import all Lasso.SCC.StreettPruneFast
import all Kraken.Separation

/-!
Memory used by the live and DFS stacks of the interned Streett search.
A live slot has three words: a status pointer, a pointer to retained
edges and their count. A DFS frame has its lowlink and mask at bytes 0
and 8. The caller retains the other eight words of each 80-byte frame.
-/

@[expose] public section

namespace GenericLasso.Interned.Stack
open GenericLace.Native Lasso Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ]

def status (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) (q : σ) : W :=
  match idx[q]? with
  | some i => BitVec.ofNat 64 i + 1
  | none => if dead.contains q then -1 else 0

/-- The status encoding read by dispatch, including both sentinels. -/
theorem status_code (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) (q : σ) :
    status idx dead q =
      match liveStatusOfP idx dead q with
      | .dead => -1
      | .live p => BitVec.ofNat 64 (p + 1)
      | .unknown => 0 := by
  unfold status liveStatusOfP
  cases idx[q]? <;> simp [BitVec.ofNat_add]
  split <;> rfl

def statusAt (ptr : σ → W) (f : σ → W) : List σ → Mem 64 → Prop
  | [] => emp
  | q :: qs => wordAt (ptr q) (f q) ⋆ statusAt ptr f qs

variable {domain : List σ} {q : σ} {ptr f g : σ → W}

omit [BEq σ] [Hashable σ] in
private theorem other (same : ∀ x, q ≠ x → g x = f x) (h : q ∉ domain) :
    statusAt ptr g domain = statusAt ptr f domain := by
  induction domain with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [statusAt, statusAt, ih h.2, same x h.1]

omit [BEq σ] [Hashable σ] in
theorem focus (nd : domain.Nodup) (hq : q ∈ domain) (ptr : σ → W)
    (same : ∀ x, q ≠ x → g x = f x) :
    ∃ F, statusAt ptr f domain = wordAt (ptr q) (f q) ⋆ F ∧
      statusAt ptr g domain = wordAt (ptr q) (g q) ⋆ F := by
  induction domain with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨notmem, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨statusAt ptr f xs, rfl, by rw [statusAt, other same notmem]⟩
    · obtain ⟨F, eq, up⟩ := ih nd hq
      have ne : q ≠ x := fun he => notmem (he ▸ hq)
      refine ⟨wordAt (ptr x) (f x) ⋆ F, ?_, ?_⟩
      · rw [statusAt, eq, sep_comm_l]
      · rw [statusAt, up, same x ne, sep_comm_l]

structure Layout (σ : Type u) where
  live : W
  dfs : W
  ptr : σ → W
  /-- Caller-owned edge data at a given address represents the state's
  retained successors and option bits. An empty row after expansion can
  have a nonzero address. Newly pushed rows start with a null pointer. -/
  retained : σ → Array σ → Array Nat → W → Prop
  empty : ∀ q, retained q #[] #[] 0

def liveSlot (p x y z : W) : Mem 64 → Prop :=
  wordAt p x ⋆ wordAt (p + 8) y ⋆ wordAt (p + 16) z

def rowAt (l : Layout σ) (base : W) (x : σ) (y : Array σ) (z : Array Nat) (m : Mem 64) : Prop :=
  ∃ e, l.retained x y z e ∧ liveSlot base (l.ptr x) e (BitVec.ofNat 64 y.size) m

omit [BEq σ] [Hashable σ] in
theorem rowAt.read {l : Layout σ} {base : W} {x : σ} {y : Array σ} {z : Array Nat}
    {m : Mem 64} {R : Mem 64 → Prop} (h : (rowAt l base x y z ⋆ R) m) :
    Cell base (l.ptr x) m := by
  obtain ⟨a, b, hu, hd, ⟨e, _, slot⟩, hr⟩ := h
  have h' : (liveSlot base (l.ptr x) e (BitVec.ofNat 64 y.size) ⋆ R) m := ⟨a,b,hu,hd,slot,hr⟩
  simp only [liveSlot, sep_assoc] at h'
  exact ⟨_, h'⟩

def dfsSlot (p x y : W) : Mem 64 → Prop :=
  wordAt p x ⋆ wordAt (p + 8) y

def liveAt (l : Layout σ) (base : W) :
    List (σ × Array σ × Array Nat) → Mem 64 → Prop
  | [] => emp
  | (x, y, z) :: xs =>
    rowAt l base x y z ⋆ liveAt l (base + 24) xs

def dfsAt (base : W) : List (Nat × Nat) → Mem 64 → Prop
  | [] => emp
  | (x, y) :: xs => dfsSlot base (.ofNat 64 x) (.ofNat 64 y) ⋆ dfsAt (base + 80) xs

def endAt (base : W) (n : Nat) (stride : W) : W :=
  base + BitVec.ofNat 64 n * stride

theorem endAt_succ (base : W) (n : Nat) (stride : W) :
    endAt base (n+1) stride = endAt (base + stride) n stride := by
  simp [endAt, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_assoc, BitVec.add_comm]

omit [BEq σ] [Hashable σ] in
theorem live_push (l : Layout σ) (base : W) (xs : List (σ × Array σ × Array Nat))
    (x : σ) (y : Array σ) (z : Array Nat) :
    liveAt l base (xs ++ [(x,y,z)]) = liveAt l base xs ⋆
      rowAt l (endAt base xs.length 24) x y z := by
  induction xs generalizing base with
  | nil => simp [liveAt, endAt, emp_sep, sep_emp]
  | cons a xs ih =>
    rcases a with ⟨u,v,w⟩
    rw [List.cons_append, liveAt, liveAt, ih, List.length_cons, endAt_succ, sep_assoc]

theorem dfs_push (base : W) (xs : List (Nat × Nat)) (x y : Nat) :
    dfsAt base (xs ++ [(x,y)]) = dfsAt base xs ⋆
      dfsSlot (endAt base xs.length 80) (.ofNat 64 x) (.ofNat 64 y) := by
  induction xs generalizing base with
  | nil => simp [dfsAt, endAt, emp_sep, sep_emp]
  | cons a xs ih =>
    rcases a with ⟨u,v⟩
    rw [List.cons_append, dfsAt, dfsAt, ih, List.length_cons, endAt_succ, sep_assoc]

def rows (aux : StreettAuxF σ) :=
  aux.live.toList.zip (aux.liveSuccs.toList.zip aux.liveOpts.toList)

def stackAt (l : Layout σ) (domain : List σ) (aux : StreettAuxF σ) : Mem 64 → Prop :=
  liveAt l l.live (rows aux) ⋆ dfsAt l.dfs aux.dstack.toList ⋆
    statusAt l.ptr (status aux.liveIndex aux.dead) domain

structure Spare where
  state : W
  succs : W
  opts : W
  low : W
  mask : W

def Spare.atSlots (v : Spare) (p d : W) :=
  liveSlot p v.state v.succs v.opts ⋆ dfsSlot d v.low v.mask

def Writes (p d r n : W) (v : Spare) (m : Mem 64) (post : Mem 64 → Prop) : Prop :=
  let m₁ := write m p r
  let m₂ := write m₁ (p+8) 0
  let m₃ := write m₂ (p+16) 0
  let m₄ := write m₃ d n
  let m₅ := write m₄ (d+8) 0
  Cell p v.state m ∧ Cell (p+8) v.succs m₁ ∧ Cell (p+16) v.opts m₂ ∧
    Cell d v.low m₃ ∧ Cell (d+8) v.mask m₄ ∧ Cell r 0 m₅ ∧ post (write m₅ r (n+1))

private theorem writes {p d r n : W} {v : Spare} {m : Mem 64} {R : Mem 64 → Prop}
    (h : (v.atSlots p d ⋆ (wordAt r 0 ⋆ R)) m) :
    Writes p d r n v m (liveSlot p r 0 0 ⋆ (dfsSlot d n 0 ⋆ (wordAt r (n+1) ⋆ R))) := by
  simp only [Writes, Spare.atSlots, liveSlot, dfsSlot, sep_assoc] at h ⊢
  refine ⟨⟨_, h⟩, ?_⟩
  have a := Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ r.toInt
  rw [sep_comm_l] at a
  refine ⟨⟨_, a⟩, ?_⟩
  have b := Mem.storeInt_sep _ 8 _ _ _ ⟨a, Int.toBytes_length _ _⟩ (0 : W).toInt
  rw [sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _)] at b
  refine ⟨⟨_, b⟩, ?_⟩
  have c := Mem.storeInt_sep _ 8 _ _ _ ⟨b, Int.toBytes_length _ _⟩ (0 : W).toInt
  rw [sep_comm_l _ (wordAt d _), sep_comm_l _ (wordAt d _), sep_comm_l _ (wordAt d _)] at c
  refine ⟨⟨_, c⟩, ?_⟩
  have e := Mem.storeInt_sep _ 8 _ _ _ ⟨c, Int.toBytes_length _ _⟩ n.toInt
  rw [sep_comm_l _ (wordAt (d+8) _), sep_comm_l _ (wordAt (d+8) _),
    sep_comm_l _ (wordAt (d+8) _), sep_comm_l _ (wordAt (d+8) _)] at e
  refine ⟨⟨_, e⟩, ?_⟩
  have f := Mem.storeInt_sep _ 8 _ _ _ ⟨e, Int.toBytes_length _ _⟩ (0 : W).toInt
  rw [sep_comm_l _ (wordAt r _), sep_comm_l _ (wordAt r _), sep_comm_l _ (wordAt r _),
    sep_comm_l _ (wordAt r _), sep_comm_l _ (wordAt r _)] at f
  refine ⟨⟨_, f⟩, ?_⟩
  rw [sep_comm_l _ (wordAt (p+8) _),
      sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _),
      sep_comm_l _ (wordAt d _), sep_comm_l _ (wordAt d _), sep_comm_l _ (wordAt d _),
      sep_comm_l _ (wordAt (d+8) _), sep_comm_l _ (wordAt (d+8) _),
      sep_comm_l _ (wordAt (d+8) _), sep_comm_l _ (wordAt (d+8) _),
      sep_comm_l _ (wordAt r _), sep_comm_l _ (wordAt r _), sep_comm_l _ (wordAt r _),
      sep_comm_l _ (wordAt r _), sep_comm_l _ (wordAt r _)]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨f, Int.toBytes_length _ _⟩ _

variable [LawfulBEq σ] [LawfulHashable σ]

theorem pushed {aux : StreettAuxF σ} (q : σ) (marks : Std.HashSet Nat)
    (hs : aux.liveSuccs.size = aux.live.size) (ho : aux.liveOpts.size = aux.live.size) :
    let out := streettPushF aux q marks
    liveStatusOfP out.1.liveIndex out.1.dead q = .live out.2 ∧
    out.1.liveSuccs.size = out.1.live.size ∧ out.1.liveOpts.size = out.1.live.size := by
  simp [liveStatusOfP, streettPushF, hs, ho]

theorem access {aux : StreettAuxF σ} {l : Layout σ} {v : Spare}
    {m : Mem 64} {R : Mem 64 → Prop} (marks : Std.HashSet Nat)
    (nd : domain.Nodup) (hq : q ∈ domain)
    (fresh : liveStatusOfP aux.liveIndex aux.dead q = .unknown)
    (hs : aux.liveSuccs.size = aux.live.size) (ho : aux.liveOpts.size = aux.live.size)
    (h : ((v.atSlots (endAt l.live aux.live.size 24) (endAt l.dfs aux.dstack.size 80) ⋆
      stackAt l domain aux) ⋆ R) m) :
    Writes (endAt l.live aux.live.size 24) (endAt l.dfs aux.dstack.size 80)
      (l.ptr q) (BitVec.ofNat 64 (streettPushF aux q marks).2) v m
      (stackAt l domain (streettPushF aux q marks).1 ⋆ R) := by
  have same : ∀ x, q ≠ x → status (aux.liveIndex.insert q aux.live.size) aux.dead x =
      status aux.liveIndex aux.dead x := by
    intro x hne
    simp [status, Std.HashMap.getElem?_insert, hne]
  obtain ⟨F, old, new⟩ := focus nd hq l.ptr same
  have updated : status (aux.liveIndex.insert q aux.live.size) aux.dead q =
      BitVec.ofNat 64 aux.live.size + 1 := by simp [status]
  have append : rows (streettPushF aux q marks).1 = rows aux ++ [(q,#[],#[])] := by
    simp only [rows, streettPushF, Array.toList_push]
    rw [List.zip_append (by simp [hs, ho]), List.zip_append (by simp [hs, ho])]
    rfl
  have len : (rows aux).length = aux.live.size := by simp [rows, hs, ho]
  rw [stackAt, old, status_code, fresh] at h
  dsimp only at h
  simp only [sep_assoc] at h
  rw [sep_comm_l _ (wordAt _ 0), sep_comm_l _ (wordAt _ 0)] at h
  rw [stackAt, append, live_push, len]
  simp only [streettPushF, Array.toList_push, dfs_push, Array.length_toList, new, updated, sep_assoc]
  rw [sep_comm_l _ (rowAt _ _ _ _ _), sep_comm_l _ (dfsSlot _ _ _), sep_comm_l _ (dfsSlot _ _ _),
    sep_comm_l _ (wordAt _ _), sep_comm_l _ (wordAt _ _)]
  obtain ⟨a,b,c,d,e,f,post⟩ := writes (n := BitVec.ofNat 64 aux.live.size) h
  refine ⟨a,b,c,d,e,f,?_⟩
  exact sep_mono (fun _ slot => ⟨0, l.empty q, slot⟩) (fun _ h => h) post

end GenericLasso.Interned.Stack
