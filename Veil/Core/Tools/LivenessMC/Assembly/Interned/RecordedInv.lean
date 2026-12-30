module

public import Recorded
public import Component
import all Close
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFast

/-! Derive the structural preconditions of component closure from Lasso's
invariant, including row bounds for components with nested open frames. -/

namespace GenericLasso.Interned.Recorded
open Lasso Lasso.InternNat

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] [Inhabited σ]
    {succs : σ → Array σ} {expand : σ → Array σ × Array (Std.HashSet Nat) × Array Nat}
    {stk : List (DFSStep σ Nat)} {a : StreettAuxF σ}

private theorem stored {α : Type u} [Inhabited α] (arr : Array α) (v : α) {j i : Nat}
    (h : j ≠ i) : (arr.setIfInBounds j v)[i]! = arr[i]! := by
  rw [getElem!_def, getElem!_def, Array.getElem?_setIfInBounds_ne h]

private theorem row_inv (inv : InvF succs expand stk a)
    (step : DFSStep σ Nat) (active : step ∈ stk) :
    InvF succs expand stk (row a step) := by
  refine ⟨inv.wf, by simp only [row, Array.size_setIfInBounds, inv.size1],
    by simp only [row, Array.size_setIfInBounds, inv.size2], inv.frames, inv.sorted, ?_, inv.witOK⟩
  intro i hi
  by_cases same : step.pos = i
  · exact Or.inl ⟨step,active,same⟩
  simp only [row, stored _ _ same]
  exact inv.retained i hi

public theorem materialize_inv (inv : InvF succs expand stk a)
    (frames : List (Frame σ Nat)) (active : ∀ f ∈ frames, f.val ∈ stk) :
    InvF succs expand stk (materialize a frames) := by
  induction frames with
  | nil => exact inv
  | cons f rest ih =>
    exact row_inv (ih (fun g hg => active g (List.mem_cons_of_mem _ hg))) _
      (active f List.mem_cons_self)

omit [BEq σ] [Hashable σ] [Inhabited σ] in
private theorem pairs_cover (keys : List σ) (ss : Array σ) (os : Array Nat) (k : Nat)
    (h : ∀ q ∈ ss, q ∈ keys) :
    ∀ e ∈ Scan.pairs ss os k, e.1 ∈ keys := by
  induction k using Scan.pairs.induct (ss := ss) with
  | case1 i lt ih =>
    rw [Scan.pairs, dite_eq_left lt]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h _ (Array.getElem_mem lt)
    · exact ih e he
  | case2 i ge => simp [Scan.pairs, ge]

omit [BEq σ] [Hashable σ] [Inhabited σ] in
private theorem buffer_cover (keys : List σ) (ss : Array (Array σ)) (os : Array (Array Nat))
    (lo : Nat) (h : ∀ i, lo ≤ i → ∀ hi : i < ss.size, ∀ q ∈ ss[i], q ∈ keys) :
    ∀ e ∈ Scan.buffer ss os lo, e.1 ∈ keys := by
  induction lo using Scan.buffer.induct (ss := ss) with
  | case1 i lt ih =>
    rw [Scan.buffer, dite_eq_left lt]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact pairs_cover keys ss[i] _ 0 (h i (Nat.le_refl _) lt) e he
    · exact ih (fun j hj => h j (by omega)) e he
  | case2 i ge => simp [Scan.buffer, ge]

private theorem closed_rows (c : Component σ) {rest : List (DFSStep σ Nat)}
    (inv : InvF succs expand (c.step :: rest) c.a)
    (all : c.a.live.toList ⊆ c.keys)
    (closed : ∀ q ∈ c.keys, ∀ v ∈ succs q, v ∈ c.keys) :
    ∀ e ∈ c.slice, e.1 ∈ c.keys := by
  apply buffer_cover
  intro i lo hi
  change i < (c.a.liveSuccs.setIfInBounds c.step.pos c.step.succ).size at hi
  have avail : i < c.a.liveSuccs.size := by simpa using hi
  have here : i < c.a.live.size := by rwa [← inv.size1]
  have key : c.a.live[i]! ∈ c.keys := by
    rw [getElem!_pos c.a.live i here]
    exact all (by simp)
  have storedRow : c.retained.liveSuccs[i] = succs c.a.live[i]! := by
    simp only [Component.retained]
    rcases Nat.eq_or_lt_of_le lo with rfl | gt
    · obtain ⟨_, a, b, _⟩ := inv.frames c.step List.mem_cons_self
      rw [Array.getElem_setIfInBounds_self, a, b]
    rw [Array.getElem_setIfInBounds_ne avail (Nat.ne_of_lt gt), ← getElem!_pos c.a.liveSuccs i avail]
    rcases inv.retained i here with ⟨f, member, pos⟩ | ⟨ok,_⟩ | orphan
    · rcases List.mem_cons.mp member with rfl | member
      · omega
      have := (List.pairwise_cons.mp inv.sorted).1 f member
      omega
    · exact ok
    · have := orphan c.step List.mem_cons_self
      omega
  rw [storedRow]
  exact closed _ key

/-- Only graph closure and the ordinary InvF invariant are needed for
status lookup, ancestor ordering, and the full successor slice. -/
public theorem component (c : Component σ) {logical : StreettAuxF σ} {rest : List (Frame σ Nat)}
    (inv : InvF succs expand (c.step :: rest.map (·.val)) logical)
    (physical : c.a = materialize logical rest)
    (all : c.a.live.toList ⊆ c.keys)
    (closed : ∀ q ∈ c.keys, ∀ v ∈ succs q, v ∈ c.keys) :
    InvF succs expand (c.step :: rest.map (·.val)) c.a ∧
    (∀ f ∈ rest, f.val.pos < c.step.pos) ∧
    (∀ (q : σ) (i : Nat), c.a.liveIndex[q]? = some i → i < c.a.live.size) ∧
    (∀ e ∈ c.slice, e.1 ∈ c.keys) := by
  have actual : InvF succs expand (c.step :: rest.map (·.val)) c.a := by
    rw [physical]
    exact materialize_inv inv rest fun f h =>
      List.mem_cons_of_mem _ (List.mem_map_of_mem h)
  exact ⟨actual, fun f h => (List.pairwise_cons.mp inv.sorted).1 _ (List.mem_map_of_mem h),
    fun q i h => (actual.wf.bwd q i h).1, closed_rows c actual all closed⟩

/-- For Lasso's packed expansion format every option word in a scanner
load is within the property width. -/
public theorem bits (cs : CompiledSpec σ L) (hw : cs.WF)
    {step : DFSStep σ Nat} (inv : InvF succs expand (step :: stk) a)
    (packed : ∀ q, (expand q).2.2 =
      if cs.numOptions = 0 then #[] else (succs q).map fun t => cs.edgeBits (q, t)) :
    ∀ e ∈ Close.edges a step, e.bits < 2 ^ (cs.numOptions + cs.numOptMarks) := by
  apply Close.bits_of_inv inv
  intro q b hb
  rw [packed] at hb
  split at hb
  · simp at hb
  · obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hb
    exact Close.edge_bound hw _

end GenericLasso.Interned.Recorded
