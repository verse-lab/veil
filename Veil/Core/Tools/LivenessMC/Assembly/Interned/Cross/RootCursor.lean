module

public import Invariant
import all Lasso.SCC.DijkstraSCC
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Cross.Search
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap

set_option maxHeartbeats 4000000
variable {σ : Type u} [BEq σ] [Hashable σ] {c : Search σ} {a : DijkstraAux σ}
  {R F : Region} {base : W} {marks : Nat} {roots : List σ} {q : σ} {m : Mem 64}

private theorem cursor_eq (c : Search σ) (marks : Nat) (a : DijkstraAux σ) (base : W)
    (roots : List σ) (R F : Region) :
    F ⋆ c.loop marks a [] (c.unread base roots ⋆ R) =
      Roots.cursor c.pass base (endAt base roots.length 8)
        (c.rootArray base roots ⋆ (F ⋆ c.loop marks a [] R)) := by
  simp only [loop,unread,Roots.cursor]
  ac_rfl

theorem exhausted (h : (F ⋆ c.loop marks a [] (c.unread base [] ⋆ R)) m) :
    Cell (c.pass+8) base m ∧ Cell (c.pass+16) base m := by
  rw [cursor_eq] at h
  simp [endAt] at h
  have access := Roots.advance h
  exact ⟨access.1,access.2.1⟩

theorem read_next (hq : q ∈ c.d.keys) (short : (q::roots).length < 2 ^ 61)
    (h : (F ⋆ c.loop marks a [] (c.unread base (q::roots) ⋆ R)) m) :
    let stop := endAt base (q::roots).length 8
    let out := write m (c.pass+8) (base+8)
    base ≠ stop ∧ Cell (c.pass+8) base m ∧ Cell (c.pass+16) stop m ∧ Cell base (c.ptr q) m ∧
    Cell (c.ptr q) (status a.liveIndex a.dead q) out ∧
    (F ⋆ c.loop marks a [] (c.unread (base+8) roots ⋆ (wordAt base (c.ptr q) ⋆ R))) out := by
  intro stop out
  rw [cursor_eq] at h
  obtain ⟨cur,last,post⟩ := Roots.advance h
  refine ⟨?_,cur,last,?_,?_,?_⟩
  · have ne := distinct base (k := 0) (n := (q::roots).length) 8 (by decide)
      (by simp) (by change _ * 8 < 2 ^ 64; omega)
    rw [show endAt base 0 8 = base by simp [endAt]] at ne
    exact ne
  · simp only [Roots.cursor,rootArray,List.map_cons,wordsAt,sep_assoc] at h
    repeat rw [sep_comm_l _ (wordAt base _)] at h
    exact ⟨_,h⟩
  · obtain ⟨_,eq,_⟩ := focus (g := status a.liveIndex a.dead) (f := status a.liveIndex a.dead)
      c.d.unique hq c.ptr (fun _ _ => rfl)
    simp only [Roots.cursor,loop,component,states,eq,sep_assoc] at post
    repeat rw [sep_comm_l _ (wordAt (c.ptr q) _)] at post
    exact ⟨_,post⟩
  · rw [cursor_eq]
    change (Roots.cursor _ _ _ _ : Region) out
    simp only [out,Roots.cursor,rootArray,List.map_cons,wordsAt,List.length_cons,endAt_succ,loop] at post ⊢
    rw [sep_assoc (wordAt base _)] at post
    repeat rw [sep_comm_l _ (wordAt base _)] at post
    repeat rw [sep_comm_l _ (wordAt base _)]
    exact post

variable [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

theorem fresh (inv : Invariant c a []) (q : σ) :
    status a.liveIndex a.dead q = 0 ↔ dijkstraGetStatus a q = .unknown := by
  constructor
  · intro h
    unfold status at h
    cases eq : a.liveIndex[q]? with
    | none =>
      have missing : ¬ a.liveIndex.contains q := by simpa using eq
      simp only [eq] at h
      simp [dijkstraGetStatus,liveStatusOf,missing]
      split at h
      · contradiction
      assumption
    | some i =>
      have got := inv.wf.bwd q i eq
      have := inv.height
      have bound : c.count * 80 < 2^64 := c.d.vertices
      simp [eq,←BitVec.toNat_inj, BitVec.toNat_add] at h
      omega
  · intro h
    rw [status_code,Invariant.fresh h]

end GenericLasso.Interned.Cross.Search
