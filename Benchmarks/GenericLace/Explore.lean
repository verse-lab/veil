module

public import Protocol

/-!
Run the whole FIFO under Kraken. Induction consumes the initial array,
then search fuel and the unread suffix of each successor row. Neither the
instruction proofs nor the model provider assume an iteration count.
-/

@[expose] public section

namespace GenericLace.Native

open Std.ExtHashMap

variable {keys roots : List W} {rows : Rows} {k : W} {st : Fifo}

private structure Stable (keys : List W) (st : Fifo) : Prop where
  seen : st.seen ⊆ keys
  nodup : st.seen.Nodup
  queue : st.queue ⊆ keys
  length : st.queue.length ≤ st.seen.length

private theorem Stable.empty : Stable keys ⟨[], []⟩ :=
  ⟨List.nil_subset _, List.nodup_nil, List.nil_subset _, Nat.le_refl _⟩

private theorem Stable.seed (inv : Stable keys st) (hk : k ∈ keys) :
    Stable keys (st.seed k) := by
  by_cases seen : k ∈ st.seen
  · simpa [Fifo.seed, seen] using inv
  rw [Fifo.seed, ite_eq_right seen]
  exact ⟨List.cons_subset.mpr ⟨hk, inv.seen⟩, List.nodup_cons.mpr ⟨seen, inv.nodup⟩,
    List.cons_subset.mpr ⟨hk, inv.queue⟩, Nat.succ_le_succ inv.length⟩

private theorem Stable.seeds (inv : Stable keys st) (h : roots ⊆ keys) :
    Stable keys (roots.foldl Fifo.seed st) := by
  induction roots generalizing st with
  | nil => exact inv
  | cons k roots ih =>
    obtain ⟨hk, rest⟩ := List.cons_subset.mp h
    exact ih (inv.seed hk) rest

private theorem Stable.pop {seen q : List W} (inv : Stable keys ⟨seen, k :: q⟩) :
    Stable keys ⟨seen, q⟩ :=
  ⟨inv.seen, inv.nodup, (List.cons_subset.mp inv.queue).2,
    Nat.le_trans (Nat.le_succ _) inv.length⟩

private theorem Stable.add (inv : Stable keys st) (hk : k ∈ keys) :
    Stable keys (st.add k) := by
  by_cases seen : k ∈ st.seen
  · simpa [Fifo.add, seen] using inv
  rw [Fifo.add, ite_eq_right seen]
  refine ⟨List.cons_subset.mpr ⟨hk, inv.seen⟩, List.nodup_cons.mpr ⟨seen, inv.nodup⟩,
    List.append_subset.mpr ⟨inv.queue, by simpa using hk⟩, ?_⟩
  simpa using inv.length

private theorem Stable.fold (inv : Stable keys st) {xs : List W} (h : xs ⊆ keys) :
    Stable keys (xs.foldl Fifo.add st) := by
  induction xs generalizing st with
  | nil => exact inv
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.cons_subset.mp h
    exact ih (inv.add hx) hxs

private theorem bounded (v : Valid keys rows) (fuel : Nat) (inv : Stable keys st) :
    search rows fuel st < 2^64 := by
  induction fuel generalizing st with
  | zero => rw [search]; decide
  | succ n ih =>
    rcases st with ⟨seen, _ | ⟨k, q⟩⟩
    · rw [search]
      have h : seen.length ≤ keys.length := inv.nodup.length_le_of_subset inv.seen
      have := v.size
      omega
    · rw [search]
      split
      · decide
      · rename_i xs he
        exact ih (inv.pop.fold (v.closed k (inv.queue (.head _)) xs he).1)

/-- The encoded clean count never wraps or aliases a reserved status. -/
theorem search_bound (v : Valid keys rows) (h : roots ⊆ keys) (fuel : Nat) :
    search rows fuel (start roots) < 2^64 :=
  bounded v fuel (Stable.empty.seeds h)

private def view (fuel : Nat) (head base : W) (st : Fifo) : V :=
  ⟨.ofNat 64 fuel, head, base, tailAddr head st.queue, .ofNat 64 (st.seen.length + 2)⟩

private theorem pop_view (n : Nat) (head base k : W) (seen q : List W) :
    (view (n+1) head base ⟨seen, k::q⟩).pop = view n (head+8) base ⟨seen,q⟩ := by
  simp only [view, V.pop, tail_cons, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat,
    BitVec.add_sub_cancel]

private theorem push_view (n : Nat) (head base k : W) (st : Fifo) :
    (view n head base st).push =
      view n head base ⟨k :: st.seen, st.queue ++ [k]⟩ := by
  simp only [view, V.push, tail_push, List.length_cons]
  rw [show st.seen.length + 1 + 2 = st.seen.length + 2 + 1 by omega, BitVec.ofNat_add]
  simp only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat]

private theorem head_ne_tail {seen q : List W} (v : Valid keys rows)
    (inv : Stable keys ⟨seen, k :: q⟩) (head : W) : head ≠ tailAddr head (k :: q) := by
  have h : (k :: q).length ≤ keys.length :=
    Nat.le_trans inv.length (inv.nodup.length_le_of_subset inv.seen)
  have := v.size
  intro eq
  have off := congrArg (fun w : W => (w - head).toNat) eq
  simp only [tailAddr, BitVec.add_comm head, BitVec.add_sub_cancel, BitVec.sub_self,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8*(k :: q).length < 2^64)]
    at off
  simp [List.length_cons] at off

private theorem ask_next {pre rest : List W} (v : Valid keys rows) (hk : k ∈ keys)
    (row : rows k = some (pre ++ rest)) :
    answer rows k (.ofNat 64 pre.length) = rest[0]?.getD 0 := by
  have len := (v.closed k hk _ row).2
  rw [List.length_append] at len
  simp only [answer, row, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pre.length < 2^64),
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]

variable {S : Type} {d : Driver S} {head base : W} {frame : Mem 64 → Prop}
  {m : Mem 64} {s : S} {fuel : Nat}

private def atLoop (d : Driver S) (keys : List W) (head base : W)
    (frame : Mem 64 → Prop) (fuel : Nat) (st : Fifo) (s : S) : Prop :=
  ∃ m n, d.loop (view fuel head base st) m s ∧ Stable keys st ∧
    keys.length ≤ n + st.seen.length ∧ arena base head n keys st.seen st.queue frame m

/-- Apply the model to successive cursor positions, using its list semantics
only to prove the result of each actual call. A fresh key always fits, even
if the remaining row is much larger than the queue capacity. -/
private theorem drive_row (blocks : Blocks d) (valid : Valid keys rows)
    (model : Provider d keys rows) (hk : k ∈ keys) {pre rest : List W}
    (row : rows k = some (pre ++ rest))
    (ask : d.ask (view fuel head base st) k (.ofNat 64 pre.length) m s)
    (inv : Stable keys st)
    {n : Nat} (space : keys.length ≤ n + st.seen.length)
    (mem : arena base head n keys st.seen st.queue frame m) :
    Eventually d.step
      (atLoop d keys head base frame fuel (rest.foldl Fifo.add st)) s := by
  induction rest generalizing st pre m s n with
  | nil =>
    refine eventually_trans _ _ _ _ (model k hk _ _ _ _ ask) ?_
    intro t h
    rw [ask_next valid hk row] at h
    exact eventually_weaken _ _ _ _ (fun _ loop => ⟨m, n, loop, inv, space, mem⟩) (blocks.finish h)
  | cons x xs ih =>
    refine eventually_trans _ _ _ _ (model k hk _ _ _ _ ask) ?_
    intro t h
    rw [ask_next valid hk row] at h
    have hx : x ∈ keys := (valid.closed k hk _ row).1 (List.mem_append_right pre (.head _))
    obtain ⟨ne0, ne1⟩ := valid.codes x hx
    have read := mem.read valid.nodup hx
    have next : rows k = some ((pre ++ [x]) ++ xs) := by simpa using row
    have cursor : BitVec.ofNat 64 (pre ++ [x]).length = BitVec.ofNat 64 pre.length + 1 := by
      rw [List.length_append, BitVec.ofNat_add]
      rfl
    rw [List.foldl_cons]
    by_cases old : x ∈ st.seen
    · simp only [flag, old, ite_true] at read
      rw [Fifo.add, ite_eq_left old]
      refine eventually_trans _ _ _ _ (blocks.duplicate h ne0 ne1 read) ?_
      intro u ask'
      exact ih next (cursor.symm ▸ ask') inv space mem
    · simp only [flag, old, ↓reduceIte] at read
      have pushed := inv.add hx
      rw [Fifo.add, ite_eq_right old] at pushed ⊢
      have len : st.seen.length + 1 ≤ keys.length :=
        pushed.nodup.length_le_of_subset pushed.seen
      have marked := mem.mark valid.nodup hx
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (show n ≠ 0 by omega)
      obtain ⟨free, written⟩ := marked.push x
      refine eventually_trans _ _ _ _ (blocks.fresh h ne0 ne1 read free) ?_
      intro u ask'
      rw [push_view _ _ _ x, ← cursor] at ask'
      exact ih next ask' pushed (by simp; omega) written

private theorem explore (blocks : Blocks d) (valid : Valid keys rows)
    (model : Provider d keys rows) (small : fuel < 2^64)
    (loop : atLoop d keys head base frame fuel st s) :
    Eventually d.step
      (Returned d keys base frame (.ofNat 64 (search rows fuel st))) s := by
  induction fuel generalizing st s head with
  | zero =>
    obtain ⟨m, _, loop, _, _, mem⟩ := loop
    rw [search]
    exact eventually_weaken _ _ _ _ (fun _ exit => ⟨_, _, _, _, _, exit, mem⟩)
      (blocks.exhausted loop rfl)
  | succ n ih =>
    obtain ⟨m, slots, loop, inv, space, mem⟩ := loop
    have nonzero : BitVec.ofNat 64 (n + 1) ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      exact Nat.succ_ne_zero _ h
    rcases st with ⟨seen, _ | ⟨key, q⟩⟩
    · rw [search]
      refine eventually_weaken _ _ _ _ (fun _ exit => ⟨_, _, _, _, _, exit, mem⟩)
        (blocks.empty loop nonzero ?_)
      simp [view, tailAddr]
    · have hk := (List.cons_subset.mp inv.queue).1
      obtain ⟨cell, popped⟩ := mem.pop
      refine eventually_trans _ _ _ _
        (blocks.pop loop nonzero (head_ne_tail valid inv head) cell) ?_
      intro t ask
      rw [pop_view] at ask
      rw [search]
      cases he : rows key with
      | none =>
        refine eventually_trans _ _ _ _ (model key hk _ _ _ _ ask) ?_
        intro u h
        simp only [answer, he] at h
        exact eventually_weaken _ _ _ _ (fun _ exit => ⟨_, _, _, _, _, exit, popped⟩)
          (blocks.fail h)
      | some xs =>
        refine eventually_trans _ _ _ _
          (drive_row blocks valid model hk (pre := []) (rest := xs) he ask inv.pop space popped) ?_
        exact fun _ h => ih (by omega) h

private theorem prepend_view (n : Nat) (head base k : W) (seen : List W) :
    (view n head base ⟨seen, seen⟩).prepend =
      view n (head - 8) base ⟨k :: seen, k :: seen⟩ := by
  simp only [view, V.prepend, tail_cons, BitVec.sub_add_cancel, List.length_cons]
  rw [show seen.length + 1 + 2 = seen.length + 2 + 1 by omega, BitVec.ofNat_add]
  simp only [BitVec.ofNat_add, BitVec.ofNat_eq_ofNat]

/-- Consume every input word without charging search fuel. The same pointer
and contents are returned to the caller, even when some keys repeat. -/
private theorem seed_all (blocks : Blocks d) (valid : Valid keys rows)
    {ptr : W} {seen pre rest : List W}
    (subset : rest ⊆ keys) (small : rest.length < 2^64)
    (seed : d.seed (view fuel head base ⟨seen, seen⟩)
      (tailAddr ptr pre) (.ofNat 64 rest.length) m s)
    (inv : Stable keys ⟨seen, seen⟩)
    (mem : SeedMem base head ptr keys seen pre rest frame m) :
    Eventually d.step (fun u => ∃ h, atLoop d keys h base (wordsAt ptr (pre ++ rest) ⋆ frame)
      fuel (rest.foldl Fifo.seed ⟨seen, seen⟩) u) s := by
  induction rest generalizing seen pre head m s with
  | nil =>
    rw [List.append_nil, List.foldl_nil]
    exact eventually_weaken _ _ _ _
      (fun _ loop => ⟨head, m, keys.length, loop, inv, Nat.le_add_right _ _, mem.finish⟩)
      (blocks.seedDone seed)
  | cons k rest ih =>
    obtain ⟨hk, sub⟩ := List.cons_subset.mp subset
    have nonzero : BitVec.ofNat 64 (k :: rest).length ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      exact Nat.succ_ne_zero _ h
    have less : rest.length < 2^64 := by simp at small; omega
    have dec : BitVec.ofNat 64 (k :: rest).length - 1 = BitVec.ofNat 64 rest.length := by
      simp only [List.length_cons, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_sub_cancel]
    obtain ⟨src, cell⟩ := mem.read valid.nodup hk
    have advance : pre ++ k :: rest = (pre ++ [k]) ++ rest := by simp
    rw [advance, List.foldl_cons]
    by_cases old : k ∈ seen
    · simp only [Fifo.seed, old, ite_true, flag] at cell ⊢
      refine eventually_trans _ _ _ _ (blocks.seedDuplicate seed nonzero src cell) ?_
      intro u next
      rw [← tail_push, dec] at next
      exact ih sub less next inv mem.duplicate
    · simp only [flag, old, ite_false] at cell
      obtain ⟨slot, updated⟩ := mem.fresh valid.nodup hk
      have pushed := inv.seed hk
      simp only [Fifo.seed, old, ite_false] at pushed ⊢
      refine eventually_trans _ _ _ _ (blocks.seedFresh seed nonzero src cell slot) ?_
      intro u next
      rw [prepend_view _ _ _ k, ← tail_push, dec] at next
      exact ih sub less next pushed updated

/-- All executions, any list of initial keys, arbitrary 64-bit fuel, and
any model provider on the finite key domain. -/
theorem Blocks.runs (blocks : Blocks d) (valid : Valid keys rows)
    (model : Provider d keys rows) : Runs d keys rows := by
  intro roots subset small f head base ptr frame m s entry empty
  refine eventually_trans _ _ _ _ (blocks.init entry) ?_
  intro t seed
  have init : d.seed (view f.toNat head base ⟨[], []⟩)
      (tailAddr ptr []) (.ofNat 64 roots.length) m t := by
    simpa [view, tailAddr] using seed
  refine eventually_trans _ _ _ _ (seed_all blocks valid subset small init Stable.empty empty) ?_
  rintro u ⟨_, loop⟩
  exact explore blocks valid model (BitVec.isLt f) loop

end GenericLace.Native
