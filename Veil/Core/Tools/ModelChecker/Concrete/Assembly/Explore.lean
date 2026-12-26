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

private theorem seedLog_outside (hs : roots ⊆ keys) (hk : k ∉ keys) (log : Marks) :
    seedLog roots st log k = log k := by
  induction roots generalizing st log with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, sub⟩ := List.cons_subset.mp hs
    have ne : k ≠ x := fun he => hk (he ▸ hx)
    rw [seedLog, ih sub]
    split <;> simp [put, ne]

private theorem rowLog_outside {xs : List W} (hs : xs ⊆ keys) (hk : k ∉ keys)
    (parent : W) (i : Nat) (log : Marks) : rowLog parent xs i st log k = log k := by
  induction xs generalizing st log i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, sub⟩ := List.cons_subset.mp hs
    have ne : k ≠ x := fun he => hk (he ▸ hx)
    rw [rowLog, ih sub]
    split <;> simp [put, ne]

private theorem runLog_outside (v : Valid keys rows) (inv : Stable keys st) (hk : k ∉ keys)
    (fuel : Nat) (log : Marks) : (runLog rows fuel st log).marks k = log k := by
  induction fuel generalizing st log with
  | zero => rfl
  | succ n ih =>
    rcases st with ⟨seen, _ | ⟨x, q⟩⟩
    · rfl
    · rw [runLog]
      split
      · rfl
      · rename_i xs he
        have sub := (v.closed x (inv.queue (.head _)) xs he).1
        rw [ih (inv.pop.fold sub), rowLog_outside sub hk]

/-- Outside its allocated domain the abstract log is the constant zero
function. These values do not require reading any machine memory. -/
theorem logged_outside (valid : Valid keys rows) (member : roots ⊆ keys) (fuel : Nat)
    (k : W) (hk : k ∉ keys) : (logged rows fuel roots).marks k = 0 := by
  rw [logged, start, runLog_outside valid (Stable.empty.seeds member) hk,
    seedLog_outside member hk]
  rfl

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
  {m : Mem 64} {s : S} {fuel : Nat} {log : Marks}

/-- A word can double as the membership test because every discovery
record is nonzero and the log changes only on first discovery. -/
private def Tracks (log : Marks) (seen : List W) : Prop :=
  ∀ x, log x ≠ 0 ↔ x ∈ seen

private theorem Tracks.fresh {seen : List W} {w : W}
    (h : Tracks log seen) (nz : w ≠ 0) : Tracks (put log k w) (k :: seen) := by
  intro x
  simp only [put, List.mem_cons]
  split
  · exact iff_of_true nz (.inl ‹x = k›)
  · exact (h x).trans (or_iff_right ‹x ≠ k›).symm

private theorem Tracks.unseen {seen : List W} (h : Tracks log seen) (fresh : k ∉ seen) :
    log k = 0 :=
  Decidable.byContradiction (fun nz => fresh ((h k).mp nz))

private def atLoop (d : Driver S) (keys : List W) (head base : W)
    (frame : Mem 64 → Prop) (fuel : Nat) (st : Fifo) (log : Marks) (s : S) : Prop :=
  ∃ m n, d.loop (view fuel head base st) m s ∧ Stable keys st ∧ Tracks log st.seen ∧
    keys.length ≤ n + st.seen.length ∧ arena base head n keys log st.queue frame m

/-- Exact rows completed before a model request. This is a specification
of the machine's past calls, never an input to the assembly. -/
inductive Visited (rows : Rows) (roots : List W) : Fifo → Prop where
  | start : Visited rows roots (Native.start roots)
  | step {seen k q xs} : Visited rows roots ⟨seen,k :: q⟩ → rows k = some xs →
      Visited rows roots (xs.foldl Fifo.add ⟨seen,q⟩)

/-- The unprocessed FIFO and the prefix of this row returned so far.
The requested key has already been interned, even on the first call. -/
structure Cursor (rows : Rows) (roots : List W) (st : Fifo) (k : W) (pre : List W) : Prop where
  path : ∃ seen q, Visited rows roots ⟨seen,k :: q⟩ ∧ st = pre.foldl Fifo.add ⟨seen,q⟩
  row : (rows k = none ∧ pre = []) ∨ ∃ rest, rows k = some (pre ++ rest)

private theorem queue_known (f : Fifo → W → Fifo) (xs : List W)
    (step : ∀ t w, t.queue ⊆ t.seen → (f t w).queue ⊆ (f t w).seen)
    (known : st.queue ⊆ st.seen) : (xs.foldl f st).queue ⊆ (xs.foldl f st).seen := by
  induction xs generalizing st with
  | nil => exact known
  | cons x xs ih => exact ih (step _ _ known)

private theorem Visited.known (h : Visited rows roots st) : st.queue ⊆ st.seen := by
  induction h with
  | start =>
    refine queue_known Fifo.seed roots ?_ (List.nil_subset _)
    intro t w known
    unfold Fifo.seed
    split
    · exact known
    exact List.cons_subset_cons _ known
  | step path next ih =>
    refine queue_known Fifo.add _ ?_ (List.cons_subset.mp ih).2
    intro t w known
    unfold Fifo.add
    split
    · exact known
    exact List.append_subset.mpr ⟨List.Subset.trans known (List.subset_cons_of_subset _ (List.Subset.refl _)),
      by simp⟩

theorem Cursor.parent {pre : List W} (h : Cursor rows roots st k pre) : k ∈ st.seen := by
  obtain ⟨seen,q,path,rfl⟩ := h.path
  clear h
  have extend (t : Fifo) (hk : k ∈ t.seen) : k ∈ (pre.foldl Fifo.add t).seen := by
    induction pre generalizing t with
    | nil => exact hk
    | cons x xs ih =>
      apply ih
      unfold Fifo.add
      split
      · exact hk
      exact List.mem_cons_of_mem _ hk
  exact extend _ (path.known (.head _))

theorem Cursor.advance {pre : List W} (h : Cursor rows roots st k pre)
    {x : W} {xs : List W} (next : rows k = some (pre ++ x :: xs)) :
    Cursor rows roots (st.add x) k (pre ++ [x]) := by
  obtain ⟨seen,q,initial,rfl⟩ := h.path
  exact ⟨⟨seen,q,initial,by simp⟩,.inr ⟨xs,by simpa using next⟩⟩

/-- After a violation no more requests are made. Otherwise the private
storage tracks the list of discovered keys, newest first. -/
def postSeen (st : Fifo) (a : W) : Option (List W) :=
  if a = 1 then none else if a = 0 then some st.seen else some (st.add a).seen

/-- History-sensitive contract for online interning. A call may extend
the table only by the key returned to Lace. The base pointer is fixed,
as it is also used to locate the model's private context. -/
def Online (d : Driver S) (keys : List W) (rows : Rows) (roots : List W) (base : W)
    (I : Option (List W) → Mem 64 → Prop) : Prop :=
  ∀ st k pre, k ∈ keys → Cursor rows roots st k pre →
    ∀ v, v.base = base → ∀ m s, d.ask v k (.ofNat 64 pre.length) m s →
      ∀ F, (F ⋆ I (some st.seen)) m →
      let a := answer rows k (.ofNat 64 pre.length)
      Eventually d.step (fun u => ∃ m', d.accept v k (.ofNat 64 pre.length) a m' u ∧
        (F ⋆ I (postSeen st a)) m') s

def RunsOnline (d : Driver S) (keys : List W) (rows : Rows) (roots : List W) (base : W)
    (I : Option (List W) → Mem 64 → Prop) : Prop :=
  roots ⊆ keys → roots.length < 2^24 →
    ∀ (fuel head ptr : W) (frame : Mem 64 → Prop) (m : Mem 64) (s : S),
    d.entry fuel head base ptr (.ofNat 64 roots.length) m s →
    InputsMem base head ptr keys roots (I (some (start roots).seen) ⋆ frame) m →
    Eventually d.step (fun u => ∃ history,
      Returned d keys base (wordsAt ptr roots ⋆ (I history ⋆ frame))
        (logged rows fuel.toNat roots) u) s

variable {I : Option (List W) → Mem 64 → Prop}

/-- Give the provider only its private region. The caller, initial array,
queue and discovery log together form the preserved frame. -/
private theorem invoke (model : Online d keys rows roots base I) (hk : k ∈ keys)
    {pre : List W} (path : Cursor rows roots st k pre) {v : V} {n : Nat} {q : List W}
    {a : W} (reply : answer rows k (.ofNat 64 pre.length) = a) (fixed : v.base = base)
    (ask : d.ask v k (.ofNat 64 pre.length) m s)
    (mem : arena base head n keys log q (frame ⋆ I (some st.seen)) m) :
    Eventually d.step (fun u => ∃ m', d.accept v k (.ofNat 64 pre.length) a m' u ∧
      arena base head n keys log q (frame ⋆ I (postSeen st a)) m') s := by
  subst a
  simp only [arena.frame] at mem ⊢
  exact model st k pre hk path v fixed m s ask _ mem

/-- Apply the model to successive cursor positions, using its list semantics
only to prove the result of each actual call. A fresh key always fits, even
if the remaining row is much larger than the queue capacity. -/
private theorem drive_row (blocks : Blocks d) (valid : Valid keys rows)
    (model : Online d keys rows roots base I) (hk : k ∈ keys) {pre rest : List W}
    (row : rows k = some (pre ++ rest)) (path : Cursor rows roots st k pre)
    (ask : d.ask (view fuel head base st) k (.ofNat 64 pre.length) m s)
    (inv : Stable keys st) (tracks : Tracks log st.seen)
    {n : Nat} (space : keys.length ≤ n + st.seen.length)
    (mem : arena base head n keys log st.queue (frame ⋆ I (some st.seen)) m) :
    Eventually d.step
      (atLoop d keys head base (frame ⋆ I (some (rest.foldl Fifo.add st).seen)) fuel (rest.foldl Fifo.add st)
        (rowLog k rest pre.length st log)) s := by
  induction rest generalizing st log pre m s n with
  | nil =>
    refine eventually_trans _ _ _ _ (invoke model hk path (ask_next valid hk row) rfl ask mem) ?_
    rintro t ⟨m, h, mem⟩
    exact eventually_weaken _ _ _ _
      (fun _ loop => ⟨m, n, loop, inv, tracks, space, mem⟩) (blocks.finish h)
  | cons x xs ih =>
    refine eventually_trans _ _ _ _ (invoke model hk path (ask_next valid hk row) rfl ask mem) ?_
    rintro t ⟨m, h, mem⟩
    have hx : x ∈ keys := (valid.closed k hk _ row).1 (List.mem_append_right pre (.head _))
    obtain ⟨ne0, ne1⟩ := valid.codes x hx
    simp only [List.getElem?_cons_zero,Option.getD_some,postSeen,ite_eq_right ne1,ite_eq_right ne0] at mem
    have read := mem.read valid.nodup hx
    have next : rows k = some ((pre ++ [x]) ++ xs) := by simpa using row
    have cursor : BitVec.ofNat 64 (pre ++ [x]).length = BitVec.ofNat 64 pre.length + 1 := by
      rw [List.length_append, BitVec.ofNat_add]
      rfl
    rw [List.foldl_cons, rowLog, ← show (pre ++ [x]).length = pre.length + 1 by simp]
    have advanced := path.advance row
    by_cases old : x ∈ st.seen
    · simp only [Fifo.add, old, ite_true] at advanced mem ⊢
      refine eventually_trans _ _ _ _ (blocks.duplicate h ne0 ne1 read ((tracks x).mpr old)) ?_
      intro u ask'
      exact ih next advanced (cursor.symm ▸ ask') inv tracks space mem
    · rw [tracks.unseen old] at read
      rw [ite_eq_right old]
      have pushed := inv.add hx
      rw [Fifo.add, ite_eq_right old] at pushed advanced mem ⊢
      have len : st.seen.length + 1 ≤ keys.length :=
        pushed.nodup.length_le_of_subset pushed.seen
      have size := (valid.closed k hk _ row).2
      rw [List.length_append] at size
      have index : (BitVec.ofNat 64 pre.length).toNat < 2^24 := by
        rw [BitVec.toNat_ofNat]
        omega
      have nz := stepWord_ne_zero (valid.codes k hk).1 (valid.bounds k hk) index
      have marked := mem.mark valid.nodup hx (stepWord k (.ofNat 64 pre.length))
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (show n ≠ 0 by omega)
      obtain ⟨free, written⟩ := marked.push x
      refine eventually_trans _ _ _ _ (blocks.fresh h ne0 ne1 read free) ?_
      intro u ask'
      rw [push_view _ _ _ x, ← cursor] at ask'
      exact ih next advanced ask' pushed (tracks.fresh nz) (by simp; omega) written

private theorem explore (blocks : Blocks d) (valid : Valid keys rows)
    (model : Online d keys rows roots base I) (small : fuel < 2^64)
    (path : Visited rows roots st)
    (loop : atLoop d keys head base (frame ⋆ I (some st.seen)) fuel st log s) :
    Eventually d.step
      (fun u => ∃ history, Returned d keys base (frame ⋆ I history) (runLog rows fuel st log) u) s := by
  induction fuel generalizing st log s head with
  | zero =>
    obtain ⟨m, _, loop, _, _, _, mem⟩ := loop
    rw [runLog]
    exact eventually_weaken _ _ _ _ (fun _ exit => ⟨some _, _, _, _, _, exit, mem⟩)
      (blocks.exhausted loop rfl)
  | succ n ih =>
    obtain ⟨m, slots, loop, inv, tracks, space, mem⟩ := loop
    have nonzero : BitVec.ofNat 64 (n + 1) ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      exact Nat.succ_ne_zero _ h
    rcases st with ⟨seen, _ | ⟨key, q⟩⟩
    · rw [runLog]
      refine eventually_weaken _ _ _ _ (fun _ exit => ⟨some _, _, _, _, _, exit, mem⟩)
        (blocks.empty loop nonzero ?_)
      simp [view, tailAddr]
    · have hk := (List.cons_subset.mp inv.queue).1
      obtain ⟨cell, popped⟩ := mem.pop
      refine eventually_trans _ _ _ _
        (blocks.pop loop nonzero (head_ne_tail valid inv head) cell) ?_
      intro t ask
      rw [pop_view] at ask
      rw [runLog]
      cases he : rows key with
      | none =>
        have pos : Cursor rows roots ⟨seen,q⟩ key [] :=
          ⟨⟨seen,q,path,rfl⟩,.inl ⟨he,rfl⟩⟩
        refine eventually_trans _ _ _ _
          (invoke model hk pos (a := 1) (by simp [answer,he]) rfl ask popped) ?_
        rintro u ⟨_, h, popped⟩
        exact eventually_weaken _ _ _ _ (fun _ exit => ⟨none, _, _, _, _, exit, popped⟩)
          (blocks.fail h)
      | some xs =>
        refine eventually_trans _ _ _ _
          (drive_row blocks valid model hk (pre := []) (rest := xs) he
            ⟨⟨seen,q,path,rfl⟩,.inr ⟨xs,he⟩⟩ ask
            inv.pop tracks space popped) ?_
        exact fun _ h => ih (by omega) (.step path he) h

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
    (inv : Stable keys ⟨seen, seen⟩) (tracks : Tracks log seen)
    (mem : SeedMem base head ptr keys log seen pre rest frame m) :
    Eventually d.step (fun u => ∃ h, atLoop d keys h base (wordsAt ptr (pre ++ rest) ⋆ frame)
      fuel (rest.foldl Fifo.seed ⟨seen, seen⟩) (seedLog rest ⟨seen, seen⟩ log) u) s := by
  induction rest generalizing seen log pre head m s with
  | nil =>
    rw [List.append_nil, List.foldl_nil]
    exact eventually_weaken _ _ _ _
      (fun _ loop => ⟨head, m, keys.length, loop, inv, tracks, Nat.le_add_right _ _, mem.finish⟩)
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
    rw [advance, List.foldl_cons, seedLog]
    by_cases old : k ∈ seen
    · simp only [Fifo.seed, old, ite_true]
      refine eventually_trans _ _ _ _
        (blocks.seedDuplicate seed nonzero src cell ((tracks k).mpr old)) ?_
      intro u next
      rw [← tail_push, dec] at next
      exact ih sub less next inv tracks mem.duplicate
    · rw [tracks.unseen old] at cell
      obtain ⟨slot, updated⟩ := mem.fresh valid.nodup hk (.ofNat 64 (k :: rest).length)
      have pushed := inv.seed hk
      simp only [Fifo.seed, old, ite_false] at pushed ⊢
      refine eventually_trans _ _ _ _ (blocks.seedFresh seed nonzero src cell slot) ?_
      intro u next
      rw [prepend_view _ _ _ k, ← tail_push, dec] at next
      exact ih sub less next pushed (tracks.fresh nonzero) updated

/-- For every admissible list of initial keys and every 64-bit fuel value,
execution returns the verdict, failing key and exact first-discovery log. -/
theorem Blocks.runsOnline (blocks : Blocks d) (valid : Valid keys rows)
    (model : Online d keys rows roots base I) : RunsOnline d keys rows roots base I := by
  intro subset small f head ptr frame m s entry empty
  refine eventually_trans _ _ _ _ (blocks.init entry) ?_
  intro t seed
  have init : d.seed (view f.toNat head base ⟨[], []⟩)
      (tailAddr ptr []) (.ofNat 64 roots.length) m t := by
    simpa [view, tailAddr] using seed
  have tracks : Tracks blank [] := by simp [Tracks, blank]
  refine eventually_trans _ _ _ _
    (seed_all blocks valid subset (by omega) init Stable.empty tracks empty) ?_
  rintro u ⟨_, loop⟩
  rw [sep_comm (I _) frame, ← sep_assoc] at loop
  refine eventually_weaken _ _ _ _ ?_ (explore blocks valid model (BitVec.isLt f) .start loop)
  rintro t ⟨history,returned⟩
  rw [sep_assoc,sep_comm frame] at returned
  exact ⟨history,returned⟩

theorem Blocks.runsWithPrivate {I : Mem 64 → Prop} (blocks : Blocks d) (valid : Valid keys rows)
    (model : ProviderWithPrivate d keys rows I) : RunsWithPrivate d keys rows I := by
  intro roots subset small f head base ptr frame m s entry empty
  have online : Online d keys rows roots base (fun _ => I) :=
    fun _ k _ hk _ v _ mem t ask F h => model k hk v _ mem t ask F h
  refine eventually_weaken _ _ _ _ ?_
    (blocks.runsOnline valid online subset small f head ptr frame m s entry empty)
  exact fun _ h => h.elim fun _ ret => ret

theorem Blocks.runs (blocks : Blocks d) (valid : Valid keys rows)
    (model : Provider d keys rows) : Runs d keys rows := by
  simpa only [RunsWithPrivate, Runs, emp_sep] using blocks.runsWithPrivate valid (model.withPrivate emp)

end GenericLace.Native
