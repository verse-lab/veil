module

public import CandidatePass
public import KeepMemory
import all Lasso.InternNat.Check
import all Kraken.Separation

/-! The filter and the DFS use the same storage. A request exposes two
unused arrays. The filter writes a prefix of each, leaving the rest free
for subsequent requests, even when it rejects every input edge. -/
@[expose] public section

namespace GenericLasso.Interned.Loop
open GenericLace.Native Lasso Lasso.InternNat Stack Std.ExtHashMap

private theorem reserve_iff (d l : W) (n : Nat) (m : Mem 64) :
    (idleEdges d n ⋆ idleLabels l n) m ↔
      ∃ slots, slots.length = n ∧ Keep.spare d l slots m := by
  induction n generalizing d l m with
  | zero =>
    simp [idleEdges, idleLabels, reserve, Keep.spare, emp_sep]
  | succ n ih =>
    let E := idleEdges (d+16) n
    let L := idleLabels (l+8) n
    let first (x : W × W) := wordAt d x.1 ⋆ wordAt (d+8) x.2
    let mark (x : W) := wordAt l x
    have split (p : W × W) (b : W) :
        (first p ⋆ E) ⋆ (mark b ⋆ L) = Keep.gap d l (p.1,p.2,b) ⋆ (E ⋆ L) := by
      unfold first mark Keep.gap
      ac_rfl
    constructor
    · intro h
      obtain ⟨p,h⟩ := reserve_take _ 16 d n _ _ h
      rw [← sep_assoc, sep_comm] at h
      obtain ⟨b,h⟩ := reserve_take _ 8 l n _ _ h
      rw [← sep_assoc, sep_comm, split p b] at h
      obtain ⟨a,z,j,t,u,v⟩ := h
      obtain ⟨xs, len, tail⟩ := (ih _ _ _).mp v
      exact ⟨(p.1,p.2,b)::xs, by simp [len], a,z,j,t,u,tail⟩
    · rintro ⟨xs, len, h⟩
      cases xs with
      | nil => simp at len
      | cons x xs =>
        obtain ⟨a,z,j,t,u,v⟩ := h
        have h' : (Keep.gap d l x ⋆ (E ⋆ L)) m :=
          ⟨a,z,j,t,u,(ih _ _ _).mpr ⟨xs,Nat.succ.inj len,v⟩⟩
        rw [← split (x.1,x.2.1) x.2.2] at h'
        exact sep_mono (reserve_pop _ 16 d n (x.1,x.2.1)) (reserve_pop _ 8 l n x.2.2) h'

namespace Arena
variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)

theorem takeRows (n : Nat) {m : Mem 64} {R : Region} (h : (c.spareRows n ⋆ R) m) :
    ∃ slots, slots.length = c.capacity - n ∧ (Keep.spare (c.edge n) (c.label n) slots ⋆ R) m := by
  obtain ⟨a,b,j,t,u,v⟩ := h
  obtain ⟨xs,len,items⟩ := (reserve_iff _ _ _ _).mp u
  exact ⟨xs,len,a,b,j,t,items,v⟩

theorem giveRows (n k : Nat) (slots : List (W × W × W)) (len : slots.length = c.capacity - n)
    (m : Mem 64) (h : Keep.free (c.edge n) (c.label n) slots k m) :
    c.spareRows (n+k) m := by
  apply (reserve_iff _ _ _ _).mpr
  refine ⟨slots.drop k, by rw [List.length_drop,len,Nat.sub_sub],?_⟩
  have shift (p r : W) : endAt (endAt p n r) k r = endAt p (n+k) r := by
    simp [endAt,BitVec.ofNat_add,BitVec.add_mul,BitVec.add_assoc]
  simpa only [Keep.free,edge,label,shift] using h

end Arena

/-- Raw model output for one request. Tags can represent either the
initial all-vertices pass or a candidate subset. The covered targets are
drawn from the original domain, even when the DFS domain is smaller. -/
structure Input (σ : Type u) where
  keys : List σ
  unique : keys.Nodup
  gen : W
  tag : σ → W
  member : σ → Bool
  test : ∀ q ∈ keys, tag q = gen ↔ member q = true
  opts : Bool
  ptr : W
  xs : List (Keep.Item σ)
  covered : ∀ x ∈ xs, x.target ∈ keys

namespace Input
set_option maxHeartbeats 1500000
variable {σ : Type u} {L : Type w} (i : Input σ)

def output : Expansion σ :=
  ⟨filterExpand (Keep.row i.opts i.xs) i.member, filterExpand_aligned _ _⟩

theorem size : i.output.val.1.size ≤ i.xs.length := by
  simp only [output, Keep.filter]
  simp only [Keep.row, List.size_toArray, List.length_map]
  exact List.length_filter_le _ _

theorem unrestricted (all : ∀ q ∈ i.keys, i.member q = true) :
    i.output.val = Keep.row i.opts i.xs := by
  simp only [output, Keep.filter]
  exact congrArg (Keep.row _) (List.filter_eq_self.mpr fun x hx => all _ (i.covered x hx))

theorem restricted {μ : Type x} [BEq σ] [Hashable σ] [Inhabited σ]
    (cs : CompiledSpec σ L) (expand : Prune.ExpansionFn σ L μ) (b : Candidate σ)
    (m : μ) (q : σ) (same : i.member = b.states.contains)
    (raw : Keep.row i.opts i.xs = (expand m (b.region cs) q).1) :
    i.output = (Recheck.restricted cs expand b m q).1 := by
  apply Subtype.ext
  simp only [output, Recheck.restricted, same, raw]

variable [BEq σ] [Hashable σ] (c : Arena σ L)
    (q : σ) (f : W) (h n : Nat) (R : Region)

def fields (f : W) : Region :=
  wordAt (c.pass+32) f ⋆ (wordAt (c.pass+240) i.ptr ⋆
    (wordAt (c.pass+248) (.ofNat 64 i.xs.length) ⋆ wordAt (c.pass+184) i.gen))

def source (f : W) : Region :=
  Keep.raw c.ptr i.opts i.ptr i.xs ⋆ (Keep.tags c.ptr i.tag i.keys ⋆ i.fields c f)

def rest (q : σ) (f : W) (h n : Nat) (R : Region) : Region :=
  c.ticket q f h n 0 ⋆ (i.fields c f ⋆ R)

def start (q : σ) (f : W) (h n : Nat) (R : Region) :=
  c.request q f h n ⋆ (i.source c f ⋆ R)

def ready (q : σ) (f : W) (h n : Nat) (R : Region) (slots : List (W × W × W)) :=
  Keep.raw c.ptr i.opts i.ptr i.xs ⋆ (Keep.tags c.ptr i.tag i.keys ⋆
    (Keep.spare (c.edge n) (c.label n) slots ⋆ i.rest c q f h n R))

theorem prepare {m : Mem 64} (mem : i.start c q f h n R m) :
    ∃ slots, slots.length = c.capacity - n ∧ i.ready c q f h n R slots m := by
  rw [start,Arena.request,sep_assoc,sep_comm_l] at mem
  obtain ⟨s,len,u⟩ := c.takeRows n mem
  refine ⟨s,len,?_⟩
  rw [source,sep_assoc (Keep.raw _ _ _ _),sep_assoc (Keep.tags _ _ _)] at u
  repeat rw [sep_comm_l _ (Keep.raw _ _ _ _)] at u
  rw [sep_comm_l _ (Keep.tags _ _ _),sep_comm_l _ (Keep.tags _ _ _)] at u
  exact u

theorem read {m : Mem 64} (mem : i.start c q f h n R m) :
    Cell (c.pass+240) i.ptr m ∧ Cell (c.pass+248) (.ofNat 64 i.xs.length) m ∧
    Cell (c.pass+72) (c.edge n) m ∧ Cell (c.pass+80) (c.label n) m ∧
    Cell (c.pass+184) i.gen m ∧ Cell (c.pass+88) (c.free n) m := by
  simp only [start,Arena.request,Arena.ticket,source,fields,sep_assoc] at mem
  repeat' apply And.intro
  · repeat rw [sep_comm_l _ (wordAt (c.pass+240) _)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt (c.pass+248) _)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt (c.pass+72) _)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt (c.pass+80) _)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt (c.pass+184) _)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt (c.pass+88) _)] at mem
    exact ⟨_,mem⟩

def filled (q : σ) (f : W) (h n : Nat) (R : Region) (slots : List (W × W × W)) :=
  c.writeRow n i.output ⋆ (Keep.free (c.edge n) (c.label n) slots i.output.val.1.size ⋆
    (Keep.raw c.ptr i.opts i.ptr i.xs ⋆ (Keep.tags c.ptr i.tag i.keys ⋆ i.rest c q f h n R)))

private theorem put {p : W} {m : Mem 64} {rest : Region} (b : W)
    (h : (wordAt p 0 ⋆ rest) m) : (wordAt p b ⋆ rest) (write m p b) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ _

theorem finish {slots : List (W × W × W)} (len : slots.length = c.capacity - n)
    {m : Mem 64} (mem : i.filled c q f h n R slots m) :
    Cell (c.pass+32) f m ∧ Cell (f+24) 0 m ∧
    (c.response q f h n i.output ⋆ (i.source c f ⋆ R)) (write m (f+24) (.ofNat 64 i.output.val.1.size)) := by
  rw [filled,sep_comm_l] at mem
  have post := sep_mono (c.giveRows n _ slots len) (fun _ x => x) mem
  rw [rest] at post
  constructor
  · rw [fields,sep_assoc (wordAt (c.pass+32) _)] at post
    repeat rw [sep_comm_l _ (wordAt (c.pass+32) _)] at post
    exact ⟨_,post⟩
  repeat rw [sep_comm_l _ (Arena.ticket _ _ _ _ _ _)] at post
  rw [Arena.ticket,sep_assoc] at post
  refine ⟨⟨_,post⟩,?_⟩
  have stored := put (.ofNat 64 i.output.val.1.size) post
  rw [Arena.response,sep_assoc,sep_assoc (Arena.writeRow _ _ _),
    sep_comm_l (Arena.writeRow _ _ _),source,sep_assoc (Keep.raw _ _ _ _),
    sep_assoc (Keep.tags _ _ _),Arena.ticket,sep_assoc]
  exact stored

end Input
end GenericLasso.Interned.Loop
