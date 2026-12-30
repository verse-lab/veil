module

public import FifoComplete

/-!
Recover an ordered path directly from the first-discovery words left in
the FIFO's marker arena. The reader needs neither the rows nor the roots.
-/

@[expose] public section

namespace GenericLasso.Fast
open GenericLace.Native

inductive Path (rows : Rows) (roots : List W) : List W → W → Prop where
  | root {x} (mem : x ∈ roots) : Path rows roots [x] x
  | step {xs k ys y} (prev : Path rows roots xs k) (row : rows k = some ys) (mem : y ∈ ys) :
      Path rows roots (xs ++ [y]) y

def readPath.go (marks : Marks) (k : W) (tail : List W) : Option (List W) :=
  let word := (marks k).toNat
  if word = 0 then none
  else if word < 2^24 then some (k :: tail)
  else readPath.go marks (.ofNat 64 (word / 2^24)) (k :: tail)
partial_fixpoint

/-- Follow the parent offsets to the initial discovery. On a failed
search, `logged_path` guarantees the reader reaches a root. -/
def readPath (out : Output) : Option (List W) :=
  readPath.go out.marks out.bad []

variable {rows : Rows} {roots keys : List W} {k y : W} {xs : List W}

theorem Path.reach (path : Path rows roots xs k) : Reach rows roots k := by
  induction path with
  | root mem => exact .root mem
  | step _ row mem ih => exact .step ih row mem

variable {marks : Marks} {st : Fifo}

private def Recorded (rows : Rows) (roots : List W) (marks : Marks) (k : W) : Prop :=
  ∃ xs, Path rows roots xs k ∧ ∀ tail, readPath.go marks k tail = some (xs ++ tail)

private theorem Recorded.root (mem : k ∈ roots) {n : Nat} (pos : 0 < n)
    (small : n < 2^24) (word : marks k = .ofNat 64 n) :
    Recorded rows roots marks k := by
  refine ⟨[k], .root mem, fun tail => ?_⟩
  rw [readPath.go, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  simp [small, Nat.ne_of_gt pos]

private theorem Recorded.step (prev : Recorded rows roots marks k)
    (row : rows k = some xs) (mem : y ∈ xs) (nz : k ≠ 0) (bound : k.toNat < 2^40)
    {i : Nat} (small : i < 2^24) (word : marks y = stepWord k (.ofNat 64 i)) :
    Recorded rows roots marks y := by
  obtain ⟨path, ok, read⟩ := prev
  refine ⟨path ++ [y], .step ok row mem, fun tail => ?_⟩
  have pos : k.toNat ≠ 0 := fun h => nz (BitVec.toNat_inj.mp h)
  have idx : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [readPath.go, word, stepWord_value bound (show (BitVec.ofNat 64 i).toNat < 2^24 by omega), idx]
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show (k.toNat * 2^24 + i) / 2^24 = k.toNat by omega, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, read, List.append_assoc]
  rfl

/-- Each discovered path can be read from any extension of the marker
array that preserves entries for the keys discovered so far. -/
private structure LogValid (rows : Rows) (roots : List W) (st : Fifo) (marks : Marks) : Prop where
  queued : st.queue ⊆ st.seen
  known : ∀ k ∈ st.seen, ∀ later : Marks, (∀ a ∈ st.seen, later a = marks a) →
    Recorded rows roots later k

private theorem LogValid.recorded (inv : LogValid rows roots st marks) (mem : k ∈ st.seen) :
    Recorded rows roots marks k :=
  inv.known k mem marks (fun _ _ => rfl)

private theorem LogValid.insert (inv : LogValid rows roots st marks) (new : y ∉ st.seen)
    {q : List W} (queued : q ⊆ y :: st.seen) {word : W}
    (add : ∀ later : Marks, (∀ a ∈ st.seen, later a = marks a) → later y = word →
      Recorded rows roots later y) :
    LogValid rows roots ⟨y :: st.seen, q⟩ (put marks y word) := by
  refine ⟨queued, ?_⟩
  intro x mem later eq
  have old (a : W) (ha : a ∈ st.seen) : later a = marks a := by
    rw [eq a (.tail _ ha), put, ite_eq_right (show a ≠ y from fun e => new (e ▸ ha))]
  rcases List.mem_cons.mp mem with rfl | mem
  · exact add later old (by simpa [put] using eq _ (.head _))
  · exact inv.known x mem later old

private theorem LogValid.seed (inv : LogValid rows roots st marks) (todo : List W)
    (sub : todo ⊆ roots) (small : todo.length < 2^24) :
    LogValid rows roots (todo.foldl Fifo.seed st) (seedLog todo st marks) := by
  induction todo generalizing st marks with
  | nil => exact inv
  | cons y ys ih =>
    rw [List.foldl_cons, seedLog, Fifo.seed]
    obtain ⟨mem, sub⟩ := List.cons_subset.mp sub
    simp only [List.length_cons] at small
    by_cases old : y ∈ st.seen
    · rw [ite_eq_left old, ite_eq_left old]
      exact ih inv sub (by omega)
    rw [ite_eq_right old, ite_eq_right old]
    apply ih _ sub (by omega)
    apply inv.insert old
    · exact List.cons_subset_cons _ inv.queued
    · exact fun _ _ word => Recorded.root mem (by simp) small word

private theorem LogValid.expand (inv : LogValid rows roots st marks) (mem : k ∈ st.seen)
    (nz : k ≠ 0) (bound : k.toNat < 2^40) (row : rows k = some xs)
    (todo : List W) (sub : todo ⊆ xs) (i : Nat) (small : i + todo.length < 2^24) :
    LogValid rows roots (todo.foldl Fifo.add st) (rowLog k todo i st marks) := by
  induction todo generalizing st marks i with
  | nil => exact inv
  | cons y ys ih =>
    rw [List.foldl_cons, rowLog, Fifo.add]
    obtain ⟨child, sub⟩ := List.cons_subset.mp sub
    simp only [List.length_cons] at small
    by_cases old : y ∈ st.seen
    · rw [ite_eq_left old, ite_eq_left old]
      exact ih inv mem sub _ (by omega)
    rw [ite_eq_right old, ite_eq_right old]
    apply ih _ (.tail _ mem) sub _ (by omega)
    apply inv.insert old
    · apply List.append_subset.mpr
      exact ⟨fun {_} h => .tail _ (inv.queued h), by simp⟩
    · intro later eq word
      exact (inv.known k mem later eq).step row child nz bound (by omega) word

private theorem LogValid.failure (inv : LogValid rows roots st marks)
    (valid : Valid keys rows) (member : roots ⊆ keys)
    (fuel : Nat) (failed : (runLog rows fuel st marks).code = 1) :
    let out := runLog rows fuel st marks
    Recorded rows roots out.marks out.bad ∧ rows out.bad = none := by
  induction fuel generalizing st marks with
  | zero => contradiction
  | succ fuel ih =>
    rcases st with ⟨seen, _ | ⟨key, q⟩⟩
    · change seen.length + 2 = 1 at failed
      omega
    · have hkey : key ∈ seen := inv.queued (.head _)
      have recKey := inv.recorded hkey
      rw [runLog] at failed ⊢
      cases row : rows key with
      | none => exact ⟨recKey, row⟩
      | some children =>
        rw [row] at failed
        have keyMem : key ∈ keys := by
          obtain ⟨_, path, _⟩ := recKey
          exact path.reach.mem_keys valid member
        have pop : LogValid rows roots ⟨seen, q⟩ marks :=
          ⟨(List.cons_subset.mp inv.queued).2, inv.known⟩
        have len := (valid.closed key keyMem children row).2
        exact ih (pop.expand hkey (valid.codes key keyMem).1 (valid.bounds key keyMem)
          row children (List.Subset.refl _) 0 (by omega)) failed

/-- A violation reported by the FIFO has a finite witness in its marker
array. Every adjacent pair follows an actual row, including when a key
was encountered more than once during discovery. -/
theorem logged_path {keys roots : List W} {rows : Rows} (valid : Valid keys rows)
    (member : roots ⊆ keys) (small : roots.length < 2^24) (fuel : Nat)
    (failed : (logged rows fuel roots).code = 1) :
    let out := logged rows fuel roots
    ∃ xs, readPath out = some xs ∧ Path rows roots xs out.bad ∧ rows out.bad = none := by
  have empty : LogValid rows roots ⟨[], []⟩ blank :=
    ⟨List.nil_subset _, fun _ h => nomatch h⟩
  have init := empty.seed roots (List.Subset.refl _) small
  obtain ⟨⟨xs, path, read⟩, bad⟩ := init.failure valid member fuel failed
  refine ⟨xs, ?_, path, bad⟩
  rw [readPath, logged, start, read, List.append_nil]

end GenericLasso.Fast
