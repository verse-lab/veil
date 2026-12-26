module

public import Heap
import all Lasso.SCC.DijkstraSCC
import all Lasso.SCC.LiveStack
import all Lasso.SCC.StreettPruneFast
import all Lasso.SCC.StreettPruneFastP
import all Pass
import all Counts
import all Flush

/-! Storage bounds from discovery and Dijkstra's two stack invariants.
The ghost count of unvisited keys decreases on every push. The assembly
stores only the number of discoveries and never computes this bound. -/
@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Loop

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ : Type u} {c : Search σ} {g : Graph σ}

structure Legal (c : Search σ) (g : Graph σ) : Prop where
  marks : g.count < 64
  coherent : ExpandCoherent g.succs g.marks g.expand
  bound : ∀ s v, ∀ m ∈ g.marks s v, m < g.count
  closed : ∀ q ∈ c.d.keys, ∀ v ∈ (g.expand q).1, v ∈ c.d.keys
  degree : ∀ q ∈ c.d.keys, (g.expand q).1.size ≤ c.d.degree

structure RowOK (c : Search σ) (f : Step σ) : Prop where
  cursor : f.idx ≤ f.succ.size
  size : f.succ.size ≤ c.d.degree
  closed : ∀ q ∈ f.succ, q ∈ c.d.keys
  labels : f.succMarks.size = f.succ.size
  bits : ∀ ms ∈ f.succMarks, marksToBitmask ms < 2 ^ 64

theorem Legal.row (ok : Legal c g) {q : σ} (hq : q ∈ c.d.keys) (pos acc : Nat) :
    RowOK c (g.frame q pos acc) := by
  refine ⟨Nat.zero_le _,ok.degree q hq,ok.closed q hq,?_,?_⟩
  · have eq := congrArg (fun x => (x.2 : Array (Std.HashSet Nat)).size) (ok.coherent q)
    simp only [Array.size_map] at eq
    exact eq.trans (congrArg (fun x => x.1.size) (ok.coherent q)).symm
  · intro ms h
    change ms ∈ (g.expand q).2.1 at h
    rw [show (g.expand q).2.1 = (g.succs q).map (g.marks q) from congrArg Prod.snd
      (ok.coherent q)] at h
    obtain ⟨v,_,rfl⟩ := Array.mem_map.mp h
    exact Lasso.marksToBitmask_lt (fun m hm => Nat.lt_trans (ok.bound q v m hm) ok.marks)

variable [BEq σ] [Hashable σ] [Inhabited σ]
    {a : DijkstraAux σ} {fs : List (Step σ)} {f : Step σ}

structure Invariant (c : Search σ) (a : DijkstraAux σ) (fs : List (Step σ)) : Prop where
  wf : DijkstraWellFormed a
  roots : DijkstraRootsWF a
  sync : DijkstraStackRoots a fs
  live : a.live.toList ⊆ c.d.keys
  fits : ∀ r ∈ a.roots.toList.reverse, RootStack.fits r
  rows : ∀ f ∈ fs, RowOK c f
  disjoint : ∀ i (hi : i < a.live.size), a.liveIndex[a.live[i]]? = some i ∧ a.live[i] ∉ a.dead
  budget : a.live.size + a.dead.size +
    (c.d.keys.filter (Pass.fresh a.liveIndex a.dead)).length ≤ c.d.keys.length

namespace Invariant

theorem initial (c : Search σ) : Invariant c dijkstraInitAux [] := by
  refine ⟨dijkstraWellFormed_init,dijkstraRootsWF_init,?_,?_,?_,?_,?_,?_⟩
  · simp [DijkstraStackRoots,DijkstraPosChain,dijkstraInitAux]
  · simp [dijkstraInitAux]
  · simp [dijkstraInitAux]
  · simp
  · simp [dijkstraInitAux]
  · simpa [dijkstraInitAux] using
      List.length_filter_le (Pass.fresh (@dijkstraInitAux σ _ _).liveIndex dijkstraInitAux.dead) c.d.keys

theorem height (h : Invariant c a fs) : a.live.size < c.count := by
  have b := h.budget
  have room := c.d.room
  unfold Search.count
  omega

theorem open_roots (h : Invariant c a (f::fs)) : 0 < a.roots.size :=
  Nat.pos_of_ne_zero (fun e => List.cons_ne_nil _ _ (h.sync.2.2.2.mpr e))

theorem stack_size (h : Invariant c a fs) : fs.length ≤ a.live.size := by
  have chain (xs : List (Step σ)) (k : Nat) (ok : DijkstraPosChain xs)
      (bound : ∀ x ∈ xs, x.pos < k) : xs.length ≤ k := by
    induction xs generalizing k with
    | nil => simp
    | cons x xs ih =>
      have lt := bound x List.mem_cons_self
      exact Nat.le_trans (Nat.succ_le_succ (ih x.pos ok.tail ok.lt_head)) lt
  exact chain fs _ h.sync.2.1 (fun _ hx => (h.sync.1 _ hx).1)

theorem roots_size (h : Invariant c a fs) : a.roots.size ≤ a.live.size := by
  have grow (i : Nat) (hi : i < a.roots.size) : i ≤ a.roots[i]!.root := by
    induction i with
    | zero => omega
    | succ i ih =>
      exact Nat.le_trans (Nat.succ_le_succ (ih (by omega)))
        (h.roots.rootsMono i _ (by omega) hi)
  apply Nat.le_of_not_lt
  intro hlt
  exact Nat.not_lt_of_ge (grow _ hlt) (h.roots.rootsLt _ hlt)

theorem room (h : Invariant c a fs) : used fs + c.d.degree ≤ c.capacity := by
  have bound (xs : List (Step σ)) (ok : ∀ x ∈ xs, RowOK c x) :
      used xs ≤ xs.length * c.d.degree := by
    induction xs with
    | nil => simp [used]
    | cons x xs ih =>
      rw [used,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add (ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)))
        (ok x List.mem_cons_self).size
  have le := Nat.mul_le_mul_right c.d.degree (Nat.lt_of_le_of_lt h.stack_size h.height)
  rw [Nat.succ_mul] at le
  exact Nat.le_trans (Nat.add_le_add_right (bound fs h.rows) _) le

theorem bump (h : Invariant c a (f::fs)) (more : f.idx < f.succ.size) :
    Invariant c a (advance f::fs) := by
  refine { h with sync := h.sync.bump _ rfl rfl, rows := ?_ }
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact { h.rows _ List.mem_cons_self with cursor := more }
  exact h.rows _ (List.mem_cons_of_mem _ hx)

variable [LawfulBEq σ] [LawfulHashable σ]

omit [Inhabited σ] in
theorem fresh {q : σ} (new : dijkstraGetStatus a q = .unknown) :
    liveStatusOfP a.liveIndex a.dead q = .unknown := by
  simp only [dijkstraGetStatus,liveStatusOf] at new
  split at new
  · contradiction
  rename_i h
  have e : a.liveIndex[q]? = none := Std.HashMap.getElem?_eq_none (by simpa using h)
  simp only [liveStatusOfP,e]
  split <;> simp_all

theorem push (h : Invariant c a fs) {q : σ} (hq : q ∈ c.d.keys)
    (new : dijkstraGetStatus a q = .unknown) (ms : Std.HashSet Nat)
    (bits : marksToBitmask ms < 2^64) (ok : RowOK c f) (state : f.state = q) (pos : f.pos = a.live.size) :
    Invariant c (dijkstraPush a q ms).1 (f::fs) := by
  let aux : StreettAuxF σ := {streettInitAuxF with live := a.live,liveIndex := a.liveIndex,dead := a.dead}
  have before : Counts.Counted 0 (a.live.size+a.dead.size) aux := ⟨by simp [aux],h.disjoint⟩
  have counted := Counts.push before q ms (fresh new)
  have decrease := Pass.push_lt (a := aux) hq (fresh new) ms
  refine ⟨dijkstraWellFormed_push a q ms h.wf new,dijkstraRootsWF_push a q ms h.roots,
    h.sync.push f state pos,?_,?_,?_,counted.2,?_⟩
  · simp only [dijkstraPush,Array.toList_push,List.append_subset]
    exact ⟨h.live,by intro v hv; simp only [List.mem_singleton] at hv; exact hv ▸ hq⟩
  · simp only [dijkstraPush,Array.toList_push,List.reverse_append,List.reverse_singleton,
      List.singleton_append]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have b := c.d.vertices
      have m := h.height
      unfold Search.count at m
      exact ⟨by dsimp; omega,by dsimp; decide,bits⟩
    exact h.fits _ hr
  · exact List.forall_mem_cons.mpr ⟨ok,h.rows⟩
  · simp only [dijkstraPush,Array.size_push]
    simp only [Pass.remaining,aux,streettPushF] at decrease
    have := h.budget
    omega

theorem merge (h : Invariant c a (f::fs)) {q : σ} (live : dijkstraGetStatus a q = .live)
    (n : Nat) (ms : Std.HashSet Nat) (bits : marksToBitmask ms < 2 ^ 64) :
    Invariant c (dijkstraUpdate n a ms q).1 (f::fs) := by
  have found : a.liveIndex.contains q = true := by
    unfold dijkstraGetStatus liveStatusOf at live
    split at live
    · assumption
    split at live <;> contradiction
  obtain ⟨vertices,index,dead⟩ := dijkstraUpdate_fields n a ms q
  refine ⟨dijkstraWellFormed_update _ _ _ _ h.wf,dijkstraRootsWF_update _ _ _ _ h.roots,
    DijkstraStackRoots.update h.wf h.roots h.open_roots found h.sync,
    by rw [vertices];exact h.live,?_,h.rows,?_,?_⟩
  · have fit := (RootStack.merge_fits (a.liveIndex.getD q 0) ((1 <<< n)-1)
      _ _ h.fits bits).2
    rw [RootStack.update] at fit
    exact fit
  · rw [vertices,index,dead];exact h.disjoint
  · rw [vertices,index,dead];exact h.budget

theorem retire (h : Invariant c a (f::fs)) :
    Invariant c (dijkstraPop a f.pos).1 fs ∧
    (dijkstraPop a f.pos).1.live.size + (dijkstraPop a f.pos).1.dead.size =
      a.live.size + a.dead.size := by
  have wf := dijkstraWellFormed_pop a f.pos h.wf
  have roots := dijkstraRootsWF_pop a f.pos h.roots
  have sync := DijkstraStackRoots.pop h.roots h.sync
  have rows : ∀ x ∈ fs, RowOK c x := fun x hx => h.rows x (List.mem_cons_of_mem _ hx)
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp
    (show a.roots.back? ≠ none from fun e => by
      have empty := Array.back?_eq_none_iff.mp e
      have := h.open_roots
      simp [empty] at this)
  by_cases eq : f.pos = r.root
  · obtain ⟨count,disjoint⟩ := Counts.flush (initial := 0)
      (calls := a.live.size+a.dead.size) f.pos a.live a.liveIndex a.dead
      ⟨by simp,h.disjoint⟩
    rw [Nat.zero_add] at count
    have le := Pass.flush_le c.d.keys f.pos a.live a.liveIndex a.dead
    refine ⟨⟨wf,roots,sync,?_,?_,rows,?_,?_⟩,?_⟩ <;>
      simp only [dijkstraPop,hr,eq,ite_true]
    · rw [Flush.live_prefix]
      exact List.Subset.trans (List.take_subset ..) h.live
    · intro x hx
      apply h.fits
      obtain ⟨rs,hr⟩ := Array.back?_eq_some_iff.mp hr
      rw [hr,Array.pop_push] at hx
      simp [hr,hx]
    · simpa only [eq] using disjoint
    · have b := h.budget
      simp only [eq] at count le
      exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq count.symm) le) b
    · simpa [eq] using count.symm
  · simp only [dijkstraPop,hr,eq,ite_false] at wf roots sync ⊢
    exact ⟨{ h with sync := sync, rows := rows },trivial⟩

end Invariant
end GenericLasso.Interned.Cross
