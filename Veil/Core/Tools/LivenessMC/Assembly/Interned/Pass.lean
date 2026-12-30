module

public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP

/-!
A finite pass of the interned Streett search. The termination argument
counts undiscovered vertices first and unconsumed DFS work second. Growing
the DFS stack is permitted only on first discovery, and retiring an SCC
cannot make a vertex undiscovered again.
-/

namespace GenericLasso.Interned.Pass
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} {μ : Type x}
  [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ] [Inhabited σ]

@[expose] public def fresh (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) (v : σ) : Bool :=
  idx[v]?.isNone && !dead.contains v

@[expose] public def remaining (keys : List σ) (a : StreettAuxF σ) :=
  (keys.filter (fresh a.liveIndex a.dead)).length

omit [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ] [Inhabited σ] in
private theorem filter_le {p q : σ → Bool} (keys : List σ) (h : ∀ x, p x → q x) :
    (keys.filter p).length ≤ (keys.filter q).length := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

omit [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ] [Inhabited σ] in
private theorem filter_lt {p q : σ → Bool} {keys : List σ} {v : σ}
    (mem : v ∈ keys) (h : ∀ x, p x → q x) (no : ¬ p v) (yes : q v) :
    (keys.filter p).length < (keys.filter q).length := by
  induction keys with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.mp mem with rfl | m
    · rw [ite_eq_right no, ite_eq_left yes, List.length_cons]
      exact Nat.lt_succ_of_le (filter_le _ h)
    have := ih m
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | grind

omit [Inhabited σ] in
private theorem push_lt {a : StreettAuxF σ} {keys : List σ} {v : σ}
    (mem : v ∈ keys) (new : liveStatusOfP a.liveIndex a.dead v = .unknown)
    (marks : Std.HashSet Nat) :
    remaining keys (streettPushF a v marks).1 < remaining keys a := by
  apply filter_lt mem
  · intro x
    simp [fresh, streettPushF, Std.HashMap.getElem?_insert]
    split <;> simp
    grind
  · simp [fresh, streettPushF]
  · unfold liveStatusOfP at new
    unfold fresh
    cases h : a.liveIndex[v]? <;> simp [h] at new ⊢
    exact new

omit [Inhabited σ] in
private theorem flush_le (keys : List σ) (pos : Nat)
    (live : Array σ) (idx : Std.HashMap σ Nat) (dead : Std.HashSet σ) :
    let r := liveFlush live idx dead pos
    (keys.filter (fresh r.2.1 r.2.2)).length ≤ (keys.filter (fresh idx dead)).length := by
  induction live, idx, dead using liveFlush.induct (pos := pos) with
  | case1 live idx dead h e => simp [liveFlush, h, e]
  | case2 live idx dead h v e ih =>
    rw [liveFlush, ite_eq_left h, e]
    apply Nat.le_trans ih
    apply filter_le
    intro x
    simp [fresh, Std.HashMap.getElem?_erase, Std.HashSet.contains_insert]
    grind
  | case3 live idx dead h => simp [liveFlush, h]

private theorem pop_le (keys : List σ) (cs : CompiledSpec σ L) (cr : Nat)
    (a : StreettAuxF σ) (f : DFSStep σ Nat) :
    remaining keys (streettPopF cs cr a f).1 ≤ remaining keys a := by
  have monotone := flush_le keys f.pos a.live a.liveIndex a.dead
  simp only [streettPopF]
  split
  · exact Nat.le_refl _
  split
  · split
    · exact monotone
    split <;> exact monotone
  split <;> exact Nat.le_refl _

@[expose] public def work : List (Frame σ Nat) → Nat
  | [] => 0
  | f :: fs => (f.val.succ.size - f.val.idx) + 1 + work fs

private def contained (keys : List σ) (stack : List (Frame σ Nat)) : Prop :=
  ∀ f ∈ stack, ∀ v ∈ f.val.succ, v ∈ keys

variable (keys : List σ) (cs : CompiledSpec σ L) (cr : Nat)
  (expand : μ → σ → Expansion σ × μ)
  (closed : ∀ m q, q ∈ keys → ∀ v ∈ (expand m q).1.val.1, v ∈ keys)

private abbrev dfs :=
  dfsGoM (streettOpsP cs cr) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0) expand

include closed in
private theorem finishes (m : μ) (a : StreettAuxF σ) (stack : List (Frame σ Nat))
    (ok : contained keys stack) : ∃ r, dfs cs cr expand m a stack = some r := by
  rw [dfs, dfsGoM.eq_def]
  match stack with
  | [] => exact ⟨_, rfl⟩
  | ⟨s, aligned⟩ :: fs =>
    let h : Frame σ Nat := ⟨{s with idx := s.idx+1}, aligned⟩
    have tail : contained keys fs := fun f hf => ok f (List.mem_cons_of_mem _ hf)
    have row : ∀ v ∈ s.succ, v ∈ keys := ok _ List.mem_cons_self
    have adv : contained keys (h :: fs) := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact row
      exact tail _ hg
    dsimp only
    split
    · rename_i ix
      have tgt := row _ (Array.getElem_mem ix)
      let marks := s.succMarks[s.idx]'(by omega)
      split
      · exact finishes m a (h :: fs) adv
      · rename_i p _
        have update : ∃ a', (streettOpsP cs cr).update a marks p = (a', false) ∧
            remaining keys a' = remaining keys a := by
          simp only [streettOpsP, streettUpdateP]
          split <;> exact ⟨_, rfl, rfl⟩
        obtain ⟨a', hu, count⟩ := update
        simp only [show s.succMarks[s.idx]'(by omega) = marks from rfl, hu,
          Bool.false_eq_true, ite_false]
        exact finishes m a' (h :: fs) adv
      · rename_i new
        let child : Frame σ Nat :=
          ⟨⟨s.succ[s.idx], a.live.size, marksToBitmask marks, (expand m s.succ[s.idx]).1.val.1,
            (expand m s.succ[s.idx]).1.val.2.1, (expand m s.succ[s.idx]).1.val.2.2, 0⟩,
            (expand m s.succ[s.idx]).1.property⟩
        have good : contained keys (child :: h :: fs) := by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact closed m _ tgt
          exact adv _ hg
        have lt := push_lt (a := a) tgt new marks
        exact finishes (expand m s.succ[s.idx]).2 (streettPushF a s.succ[s.idx] marks).1
          (child :: h :: fs) good
    · have le := pop_le keys cs cr a s
      simp only [streettOpsP]
      cases he : streettPopF cs cr a s with
      | mk a' found =>
        rw [he] at le
        cases found
        · exact finishes m a' fs tail
        · exact ⟨_, rfl⟩
termination_by (remaining keys a, work stack)
decreasing_by
  all_goals simp_wf
  all_goals simp only [work, remaining, h] at *
  all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega
                  | rw [count]; apply Prod.Lex.right; omega
                  | exact (Nat.lt_or_eq_of_le le).elim (fun h => Prod.Lex.left _ _ h)
                      (fun he => by rw [he]; apply Prod.Lex.right; omega)

include closed in
private theorem roots_finish (roots : List σ) (m : μ) (a : StreettAuxF σ)
    (allowed : roots ⊆ keys) :
    ∃ r, genericDFSGoM (streettOpsP cs cr) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0)
      expand roots m a = some r := by
  induction roots generalizing m a with
  | nil => exact ⟨_, rfl⟩
  | cons q qs ih =>
    have tail : qs ⊆ keys := fun _ h => allowed (List.mem_cons_of_mem _ h)
    rw [genericDFSGoM]
    split
    · have hq := allowed List.mem_cons_self
      let f : Frame σ Nat :=
        ⟨⟨q, a.live.size, 0, (expand m q).1.val.1, (expand m q).1.val.2.1, (expand m q).1.val.2.2, 0⟩,
          (expand m q).1.property⟩
      have valid : contained keys [f] := by
        intro g hg
        have hg' := List.mem_singleton.mp hg
        subst g
        exact closed m _ hq
      obtain ⟨⟨found, a', m'⟩, h⟩ := finishes keys cs cr expand closed (expand m q).2
        (streettPushF a q ∅).1 [f] valid
      change dfsFromRootM (streettOpsP cs cr) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0) expand m a q = _ at h
      rw [h]
      cases found
      · exact ih m' a' tail
      · exact ⟨_, rfl⟩
    · exact ih m a tail
    · exact ih m a tail

include closed in
/-- On any closed finite vertex domain the reference search always finishes,
for arbitrary initial states and expansion order. No fuel or success premise. -/
public theorem streettRunM_total (roots : List σ) (m : μ) (allowed : roots ⊆ keys) :
    ∃ r, streettRunM cs cr expand roots m = some r :=
  roots_finish keys cs cr expand closed roots m streettInitAuxF allowed

end GenericLasso.Interned.Pass
