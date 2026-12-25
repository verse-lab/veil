module

@[expose] public section

namespace Veil.ModelChecker

/-- Split `[0, totalSize)` into `max 1 numSplits` half-open ranges `(left, right)`.
The first `totalSize % max 1 numSplits` ranges each get one extra element. -/
def computeChunkRanges (numSplits : Nat) (totalSize : Nat) : List (Nat × Nat) :=
  let numSplits := max 1 numSplits
  let chunkSize := totalSize / numSplits
  let remainder := totalSize % numSplits
  let boundary := boundary chunkSize remainder
  List.range numSplits |>.map fun i => (boundary i, boundary (i + 1))
where
  boundary (chunkSize remainder i : Nat) : Nat := i * chunkSize + min i remainder

open computeChunkRanges (boundary)

private theorem chunkBoundary_mono (chunkSize remainder : Nat) {i j : Nat} (h : i ≤ j) :
    boundary chunkSize remainder i ≤ boundary chunkSize remainder j :=
  Nat.add_le_add (Nat.mul_le_mul_right chunkSize h)
    (Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left i remainder) h, Nat.min_le_right i remainder⟩)

private theorem chunkBoundary_end (n : Nat) {k : Nat} (hk : 0 < k) :
    boundary (n / k) (n % k) k = n := by
  rw [boundary, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt n hk)), Nat.div_add_mod]

/-- Each chunk range has ordered endpoints within the total size. -/
theorem computeChunkRanges_valid (numSplits n : Nat) :
    ∀ lr ∈ computeChunkRanges numSplits n, lr.1 ≤ lr.2 ∧ lr.2 ≤ n := by
  intro lr h_lr_in
  simp only [computeChunkRanges, List.mem_map, List.mem_range] at h_lr_in
  obtain ⟨i, h_i_in, rfl⟩ := h_lr_in
  have hEnd := chunkBoundary_end n (Nat.le_max_left 1 numSplits)
  exact ⟨chunkBoundary_mono _ _ (Nat.le_succ i),
    Nat.le_trans (chunkBoundary_mono _ _ h_i_in) (Nat.le_of_eq hEnd)⟩

/-- Every index below the total size lies in a chunk range. -/
theorem computeChunkRanges_cover (numSplits n : Nat) :
    ∀ i, i < n → ∃ lr ∈ computeChunkRanges numSplits n, lr.1 ≤ i ∧ i < lr.2 := by
  intro i hi
  let k := max 1 numSplits
  let cut := boundary (n / k) (n % k)
  have hCover (j : Nat) : i < cut j → ∃ c < j, cut c ≤ i ∧ i < cut (c + 1) := by
    induction j with
    | zero => simp [cut, boundary]
    | succ j ih =>
      intro hj
      by_cases hLeft : i < cut j
      · obtain ⟨c, hc, hlo, hhi⟩ := ih hLeft
        exact ⟨c, Nat.lt_succ_of_lt hc, hlo, hhi⟩
      · exact ⟨j, Nat.lt_succ_self j, Nat.le_of_not_gt hLeft, hj⟩
  have hEnd : cut k = n := chunkBoundary_end n (Nat.le_max_left 1 numSplits)
  obtain ⟨c, hc, hlo, hhi⟩ := hCover k (by simpa only [hEnd] using hi)
  exact ⟨(cut c, cut (c + 1)), List.mem_map_of_mem (List.mem_range.mpr hc), hlo, hhi⟩

private theorem chunkBoundary_length_bounds (chunkSize remainder i : Nat) :
    let len := boundary chunkSize remainder (i + 1) - boundary chunkSize remainder i
    chunkSize ≤ len ∧ len ≤ chunkSize + 1 := by
  simp only [boundary, Nat.add_mul, Nat.one_mul]
  omega

/-- Any two chunk lengths differ by at most one. -/
theorem computeChunkRanges_balanced (numSplits n : Nat) :
    ∀ a ∈ computeChunkRanges numSplits n, ∀ b ∈ computeChunkRanges numSplits n,
      a.2 - a.1 ≤ b.2 - b.1 + 1 := by
  intro a ha b hb
  simp only [computeChunkRanges, List.mem_map] at ha hb
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  have hUpper := (chunkBoundary_length_bounds (n / max 1 numSplits) (n % max 1 numSplits) i).2
  have hLower := (chunkBoundary_length_bounds (n / max 1 numSplits) (n % max 1 numSplits) j).1
  exact Nat.le_trans hUpper (Nat.add_le_add_right hLower 1)

end Veil.ModelChecker
