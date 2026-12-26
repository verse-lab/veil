module

public import Protocol

/-!
A completed FIFO search reports a violation precisely when a failing row
is reachable. Expanding one key costs one unit of fuel, and the final
empty-queue test costs one more.
-/

@[expose] public section

namespace GenericLace.Native

/-- A path starts at any root and follows entries of successful rows. -/
inductive Reach (rows : Rows) (roots : List W) : W → Prop where
  | root {k} (mem : k ∈ roots) : Reach rows roots k
  | step {k x xs} (prev : Reach rows roots k) (row : rows k = some xs) (mem : x ∈ xs) :
      Reach rows roots x

variable {keys roots : List W} {rows : Rows} {k : W}

theorem Reach.mem_keys (path : Reach rows roots k) (valid : Valid keys rows)
    (member : roots ⊆ keys) : k ∈ keys := by
  induction path with
  | root mem => exact member mem
  | step _ row mem ih => exact (valid.closed _ ih _ row).1 mem

/-- After expanding `n` keys, the remaining discoveries are queued.
While scanning the roots or a row, its unread suffix still contributes
to coverage. Once the suffix is empty, every expanded key has all its
children in the seen set. -/
private structure Work (rows : Rows) (roots : List W) (n : Nat) (st : Fifo)
    (pending : List W) : Prop where
  nodup : st.seen.Nodup
  count : st.seen.length = n + st.queue.length
  queued : st.queue ⊆ st.seen
  known : ∀ k ∈ st.seen ++ pending, Reach rows roots k
  seeded : roots ⊆ st.seen ++ pending
  expanded : ∀ k ∈ st.seen, k ∉ st.queue →
    ∃ xs, rows k = some xs ∧ xs ⊆ st.seen ++ pending

variable {st : Fifo} {n : Nat} {xs : List W}

private theorem Work.duplicate (inv : Work rows roots n st (k :: xs)) (old : k ∈ st.seen) :
    Work rows roots n st xs := by
  have sub : st.seen ++ k :: xs ⊆ st.seen ++ xs :=
    List.append_subset.mpr ⟨List.subset_append_left ..,
      List.cons_subset.mpr ⟨List.mem_append_left _ old, List.subset_append_right ..⟩⟩
  refine ⟨inv.nodup, inv.count, inv.queued, ?_, inv.seeded.trans sub, ?_⟩
  · intro y hy
    apply inv.known
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (.tail _ h)
  · intro y hy out
    obtain ⟨ys, eq, cover⟩ := inv.expanded y hy out
    exact ⟨ys, eq, cover.trans sub⟩

private theorem Work.fresh (inv : Work rows roots n st (k :: xs)) (new : k ∉ st.seen)
    {q : List W} (mem : ∀ y, y ∈ q ↔ y = k ∨ y ∈ st.queue)
    (len : q.length = st.queue.length + 1) :
    Work rows roots n ⟨k :: st.seen, q⟩ xs := by
  have same (y : W) : y ∈ (k :: st.seen) ++ xs ↔ y ∈ st.seen ++ k :: xs := by
    simp only [List.mem_append, List.mem_cons, or_assoc, or_left_comm]
  have sub : st.seen ++ k :: xs ⊆ (k :: st.seen) ++ xs := fun {y} => (same y).mpr
  refine ⟨List.nodup_cons.mpr ⟨new, inv.nodup⟩, ?_, ?_,
    fun y hy => inv.known y ((same y).mp hy), inv.seeded.trans sub, ?_⟩
  · simp [len, inv.count, Nat.add_assoc]
  · intro y hy
    exact List.mem_cons.mpr (((mem y).mp hy).imp_right (fun h => inv.queued h))
  · intro y hy out
    have ne : y ≠ k := fun eq => out ((mem y).mpr (.inl eq))
    obtain ⟨ys, eq, cover⟩ := inv.expanded y (List.mem_of_ne_of_mem ne hy)
      (fun h => out ((mem y).mpr (.inr h)))
    exact ⟨ys, eq, cover.trans sub⟩

private theorem Work.scan (inv : Work rows roots n st xs) {f : Fifo → W → Fifo}
    (mode : f = Fifo.seed ∨ f = Fifo.add) :
    Work rows roots n (xs.foldl f st) [] := by
  induction xs generalizing st with
  | nil => exact inv
  | cons k xs ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases old : k ∈ st.seen
    · rcases mode with rfl | rfl <;> simpa [Fifo.seed, Fifo.add, old] using inv.duplicate old
    · rcases mode with rfl | rfl
      · rw [Fifo.seed, ite_eq_right old]
        exact inv.fresh old (fun _ => List.mem_cons) rfl
      · rw [Fifo.add, ite_eq_right old]
        exact inv.fresh old (by simp [or_comm]) (by simp)

private theorem Work.start (rows : Rows) (roots : List W) :
    Work rows roots 0 (GenericLace.Native.start roots) [] := by
  have init : Work rows roots 0 ⟨[], []⟩ roots :=
    ⟨List.nodup_nil, rfl, List.nil_subset _, fun _ h => .root h, List.Subset.refl _,
      fun _ h => nomatch h⟩
  exact init.scan (.inl rfl)

private theorem Work.reachable (inv : Work rows roots n st []) (mem : k ∈ st.queue) :
    Reach rows roots k :=
  inv.known k (List.mem_append_left _ (inv.queued mem))

private theorem Work.pop {seen q : List W} (inv : Work rows roots n ⟨seen, k :: q⟩ [])
    (row : rows k = some xs) :
    Work rows roots (n + 1) (xs.foldl Fifo.add ⟨seen, q⟩) [] := by
  have sub : seen ++ [] ⊆ seen ++ xs := by simp
  apply Work.scan (mode := .inr rfl)
  refine ⟨inv.nodup, ?_, (List.cons_subset.mp inv.queued).2, ?_, inv.seeded.trans sub, ?_⟩
  · simpa [Nat.add_assoc, Nat.add_comm 1] using inv.count
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact inv.known y (List.mem_append_left _ h)
    · exact .step (inv.reachable (.head _)) row h
  · intro y hy out
    by_cases eq : y = k
    · subst y
      exact ⟨xs, row, List.subset_append_right ..⟩
    obtain ⟨ys, eq, cover⟩ := inv.expanded y hy (by simp [eq, out])
    exact ⟨ys, eq, cover.trans sub⟩

private theorem Work.safe {seen : List W} (inv : Work rows roots n ⟨seen, []⟩ [])
    (path : Reach rows roots k) : rows k ≠ none := by
  have closed (y : W) (hy : y ∈ seen) : ∃ xs, rows y = some xs ∧ xs ⊆ seen := by
    simpa using inv.expanded y hy (by simp)
  have hk : k ∈ seen := by
    induction path with
    | root mem => simpa using inv.seeded mem
    | step _ row mem ih =>
      obtain ⟨xs, eq, sub⟩ := closed _ ih
      rw [row] at eq
      cases eq
      exact sub mem
  obtain ⟨_, row, _⟩ := closed _ hk
  simp [row]

/-- Fuel exhaustion witnesses at least one distinct reachable key per
iteration. All other return codes decide reachability of a failing row. -/
private theorem classify (inv : Work rows roots n st []) (fuel : Nat) :
    (search rows fuel st = 0 ∧ ∃ seen : List W, seen.Nodup ∧
      (∀ k ∈ seen, Reach rows roots k) ∧ n + fuel ≤ seen.length) ∨
    (search rows fuel st ≠ 0 ∧ (search rows fuel st = 1 ↔
      ∃ k, Reach rows roots k ∧ rows k = none)) := by
  induction fuel generalizing st n with
  | zero =>
    exact .inl ⟨rfl, st.seen, inv.nodup, fun y h => inv.known y (List.mem_append_left _ h),
      by rw [inv.count]; omega⟩
  | succ fuel ih =>
    rcases st with ⟨seen, _ | ⟨key, q⟩⟩
    · rw [search]
      refine .inr ⟨by omega, fun h => by omega, ?_⟩
      rintro ⟨_, path, bad⟩
      exact (inv.safe path bad).elim
    · rw [search]
      split
      · rename_i row
        exact .inr ⟨by decide, iff_of_true rfl ⟨key, inv.reachable (.head _), row⟩⟩
      · rename_i xs row
        rw [show n + (fuel + 1) = n + 1 + fuel by omega]
        exact ih (inv.pop row)

/-- A conclusive result is correct at any fuel budget, without requiring
a bound on the number of reachable keys. -/
theorem correct_of_ne_zero (fuel : Nat) (finished : search rows fuel (start roots) ≠ 0) :
    search rows fuel (start roots) = 1 ↔ ∃ k, Reach rows roots k ∧ rows k = none :=
  ((classify (Work.start rows roots) fuel).resolve_left (fun h => finished h.1)).2

/-- One more unit of fuel than the size of the key space suffices to
decide whether any failing row is reachable. -/
theorem complete (valid : Valid keys rows) (member : roots ⊆ keys)
    (fuel : Nat) (enough : keys.length < fuel) :
    search rows fuel (start roots) ≠ 0 ∧
      (search rows fuel (start roots) = 1 ↔ ∃ k, Reach rows roots k ∧ rows k = none) := by
  apply (classify (Work.start rows roots) fuel).resolve_left
  rintro ⟨_, seen, nodup, known, count⟩
  have sub : seen ⊆ keys := fun {y} h => (known y h).mem_keys valid member
  have := nodup.length_le_of_subset sub
  omega

end GenericLace.Native
