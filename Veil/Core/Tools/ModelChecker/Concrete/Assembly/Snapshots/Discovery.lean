module

public import Storage
public import FifoComplete

/-!
Logical names for the snapshots allocated by the online checker. The order
is defined in this proof only. The binary starts with an empty intern table.
-/

@[expose] public section

namespace GenericLace.Native.Snapshots.Discovery

variable {α : Type} [DecidableEq α]

structure Queue (α : Type) where
  seen : List α
  todo : List α

def add (q : Queue α) (x : α) : Queue α :=
  if x ∈ q.seen then q else ⟨q.seen ++ [x], q.todo ++ [x]⟩

private theorem scan (q : Queue α) (xs : List α) (nd : q.seen.Nodup) :
    ∃ ys, (xs.foldl add q) = ⟨q.seen ++ ys, q.todo ++ ys⟩ ∧ ys ⊆ xs ∧
      xs ⊆ q.seen ++ ys ∧ (q.seen ++ ys).Nodup := by
  induction xs generalizing q with
  | nil => exact ⟨[], by simp [nd]⟩
  | cons x xs ih =>
    rw [List.foldl_cons, add]
    split
    · rename_i h
      obtain ⟨ys, eq, sub, inc, unique⟩ := ih q nd
      exact ⟨ys, eq, fun _ m => List.mem_cons_of_mem _ (sub m),
        List.cons_subset.mpr ⟨List.mem_append_left _ h, inc⟩, unique⟩
    · rename_i h
      obtain ⟨ys, eq, sub, inc, unique⟩ := ih ⟨q.seen ++ [x],q.todo ++ [x]⟩
        (by simp [List.nodup_append, nd]; rintro _ m rfl; exact h m)
      refine ⟨x :: ys, by simpa using eq, List.cons_subset_cons _ sub, ?_, by simpa using unique⟩
      exact List.cons_subset.mpr ⟨by simp, by simpa using inc⟩

inductive Drains (next : α → List α) : Queue α → List α → Prop where
  | done {seen} : Drains next ⟨seen, []⟩ seen
  | step {seen x todo all} : Drains next ((next x).foldl add ⟨seen,todo⟩) all →
      Drains next ⟨seen,x::todo⟩ all

variable {next : α → List α} {reachable : α → Prop} {all : List α}

structure Bound (next : α → List α) (reachable : α → Prop) : Prop where
  step : ∀ s, reachable s → ∀ t ∈ next s, reachable t
  small : ∀ xs : List α, xs.Nodup → (∀ x ∈ xs, reachable x) → xs.length < 2 ^ 37
  row : ∀ s, reachable s → (next s).length < 2 ^ 24

private theorem drains (b : Bound next reachable) (fuel : Nat) (q : Queue α)
    (room : 2^37 + q.todo.length ≤ q.seen.length + fuel)
    (nd : q.seen.Nodup) (sub : q.todo ⊆ q.seen) (reach : ∀ x ∈ q.seen, reachable x)
    (closed : ∀ x ∈ q.seen, x ∈ q.todo ∨ next x ⊆ q.seen) :
    ∃ all, Drains next q all ∧ all.Nodup ∧ (∀ x ∈ all, reachable x) ∧
      ∀ x ∈ all, next x ⊆ all := by
  induction fuel generalizing q with
  | zero => have := b.small _ nd reach; omega
  | succ f ih =>
    rcases q with ⟨seen, _ | ⟨x,todo⟩⟩
    · exact ⟨seen, .done, nd, reach, fun y m => (closed y m).resolve_left (by simp)⟩
    · simp only [List.length_cons] at *
      obtain ⟨ys, eq, added, inc, unique⟩ := scan ⟨seen,todo⟩ (next x) nd
      have old : seen ⊆ seen ++ ys := List.subset_append_left ..
      have ready : ∀ y ∈ seen ++ ys, reachable y := by
        intro y m
        rcases List.mem_append.mp m with h | h
        · exact reach y h
        · exact b.step x (reach x (sub (by simp))) y (added h)
      have done : ∀ y ∈ seen ++ ys, y ∈ todo ++ ys ∨ next y ⊆ seen ++ ys := by
        intro y m
        rcases List.mem_append.mp m with h | h
        · rcases closed y h with t | t
          · rcases List.mem_cons.mp t with rfl | t
            · exact .inr inc
            · exact .inl (List.mem_append_left _ t)
          · exact .inr (List.Subset.trans t old)
        · exact .inl (List.mem_append_right _ h)
      obtain ⟨all, d, rest⟩ := ih ⟨seen ++ ys, todo ++ ys⟩ (by simp; omega) unique
        (List.append_subset.mpr ⟨List.Subset.trans (List.cons_subset.mp sub).2 old, List.subset_append_right ..⟩) ready done
      exact ⟨all, .step (by rw [eq]; exact d), rest⟩

private theorem prefix_scan (q : Queue α) (xs : List α) :
    q.seen <+: (xs.foldl add q).seen := by
  induction xs generalizing q with
  | nil => exact List.prefix_refl _
  | cons x xs ih =>
    apply List.IsPrefix.trans _ (ih (add q x))
    unfold add
    split <;> simp

theorem Drains.prefix {q : Queue α} (d : Drains next q all) : q.seen <+: all := by
  induction d with
  | done => exact List.prefix_refl _
  | @step seen x todo _ _ ih => exact List.IsPrefix.trans (prefix_scan ⟨seen,todo⟩ (next x)) ih

def key (all : List α) (x : α) := ordinal (all.idxOf x)
def decode (root : α) (all : List α) (i : W) := all[i.toNat / 8 - 1]?.getD root

private theorem code (size : all.length < 2^37) {x : α} (mem : x ∈ all) :
    (key all x).toNat = (all.idxOf x + 1) * 8 ∧ (key all x).toNat < 2^40 := by
  have := List.idxOf_lt_length_iff.mpr mem
  simp only [key, ordinal, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem inverse (size : all.length < 2^37) (root : α) {x : α} (mem : x ∈ all) :
    decode root all (key all x) = x := by
  unfold decode
  rw [(code size mem).1, Nat.mul_div_cancel _ (by decide : 0 < 8), Nat.add_sub_cancel,
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mem), List.getElem_idxOf]
  rfl

structure Order (root : α) (next : α → List α) (reachable : α → Prop) (all : List α) : Prop where
  bound : Bound next reachable
  run : Drains next ⟨[root],[root]⟩ all
  nodup : all.Nodup
  reach : ∀ x ∈ all, reachable x
  closed : ∀ x ∈ all, next x ⊆ all

variable {root : α} {ok : α → Prop} [DecidablePred ok] {pack : α → Payload} {width : Nat}

theorem order (init : reachable root) (b : Bound next reachable) :
    ∃ all, Order root next reachable all := by
  obtain ⟨all, d, nd, r, c⟩ := drains b (2^37) ⟨[root],[root]⟩ (by simp) (by simp)
    (List.Subset.refl _) (by simpa) (fun _ m => .inl m)
  exact ⟨all,b,d,nd,r,c⟩

theorem Order.size (o : Order root next reachable all) : all.length < 2 ^ 37 :=
  o.bound.small _ o.nodup o.reach

theorem Order.initial (o : Order root next reachable all) : root ∈ all :=
  o.run.prefix.subset (by simp)

theorem Order.first (o : Order root next reachable all) : key all root = 8 := by
  obtain ⟨tail, eq⟩ := o.run.prefix
  change [root] ++ tail = all at eq
  rw [← eq, key]
  simp [ordinal]

def catalog (root : α) (next : α → List α) (ok : α → Prop) [DecidablePred ok]
    (pack : α → Payload) (width : Nat) (all : List α) : Catalog where
  keys := all.map (key all)
  rows i := if ok (decode root all i) then some ((next (decode root all i)).map (key all)) else none
  roots := [8]
  payload i := pack (decode root all i)
  width := width

private def repr (all : List α) (q : Queue α) : Fifo :=
  ⟨(q.seen.map (key all)).reverse, q.todo.map (key all)⟩

private theorem fold (size : all.length < 2^37) (xs : List α) (q : Queue α)
    (sub : (xs.foldl add q).seen ⊆ all) :
    (xs.map (key all)).foldl Fifo.add (repr all q) = repr all (xs.foldl add q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih _ sub]
    congr 1
    have old := List.Subset.trans (prefix_scan (add q x) xs).subset sub
    simp only [Fifo.add, repr, List.mem_reverse]
    unfold add at *
    by_cases h : x ∈ q.seen
    · simp [h, show key all x ∈ q.seen.map (key all) from List.mem_map_of_mem h]
    · rw [ite_eq_right h] at old ⊢
      have sub' := List.append_subset.mp old
      split
      · rename_i m
        obtain ⟨y,mem,eq⟩ := List.mem_map.mp m
        have eq' := congrArg (decode x all) eq
        rw [inverse size x (sub'.1 mem), inverse size x (sub'.2 (by simp))] at eq'
        exact False.elim (h (eq' ▸ mem))
      · simp

private theorem visited (o : Order root next reachable all) {st : Fifo}
    (path : Visited (catalog root next ok pack width all).rows [8] st) :
    ∃ q, Drains next q all ∧ q.todo ⊆ all ∧ st = repr all q := by
  induction path with
  | start =>
    refine ⟨_,o.run, (by simp [o.initial]), ?_⟩
    simp [start, Fifo.seed, repr, o.first]
  | @step seen k todo xs _ row ih =>
    obtain ⟨⟨prev, _ | ⟨x,rest⟩⟩, d, sub, eq⟩ := ih
    · simp [repr] at eq
    simp only [repr, List.map_cons, Fifo.mk.injEq, List.cons.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    have m := sub (show x ∈ x :: rest by simp)
    simp only [catalog, inverse o.size root m] at row
    split at row
    · cases row
      cases d with
      | step d =>
        refine ⟨_, d, ?_, fold o.size (next x) ⟨prev,rest⟩ d.prefix.subset⟩
        have nd := List.Nodup.sublist (prefix_scan ⟨prev,rest⟩ (next x) |>.trans d.prefix).sublist o.nodup
        obtain ⟨ys, eq, addSub, _⟩ := scan ⟨prev,rest⟩ (next x) nd
        rw [eq]
        exact List.append_subset.mpr ⟨(List.cons_subset.mp sub).2,
          List.Subset.trans addSub (o.closed _ m)⟩
    · contradiction

private theorem ordinal_of_new (o : Order root next reachable all)
    {st : Fifo} {i x : W} {pre xs : List W}
    (c : Cursor (catalog root next ok pack width all).rows [8] st i pre)
    (row : (catalog root next ok pack width all).rows i = some (pre ++ x :: xs))
    (fresh : x ∉ st.seen) : x = ordinal st.seen.length := by
  obtain ⟨seen,todo,path,rfl⟩ := c.path
  obtain ⟨⟨prev, _ | ⟨s,rest⟩⟩, d, sub, eq⟩ := visited o path
  · simp [repr] at eq
  simp only [repr, List.map_cons, Fifo.mk.injEq, List.cons.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  have m := sub (show s ∈ s :: rest by simp)
  simp only [catalog, inverse o.size root m] at row
  split at row
  · obtain ⟨before,after,parts,rfl,h⟩ := List.map_eq_append_iff.mp (Option.some.inj row)
    obtain ⟨y,ys,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp h
    cases d with
    | step d =>
      rw [parts, List.foldl_append, List.foldl_cons] at d
      let q := before.foldl add (⟨prev,rest⟩ : Queue α)
      have pref : (add q y).seen <+: all := (prefix_scan _ ys).trans d.prefix
      have sub' : q.seen ⊆ all := (List.IsPrefix.trans
        (show q.seen <+: (add q y).seen from by unfold add; split <;> simp) pref).subset
      have fields := fold o.size before ⟨prev,rest⟩ sub'
      simp only [repr] at fields
      rw [fields] at fresh ⊢
      change key all y ∉ (q.seen.map (key all)).reverse at fresh
      have new : y ∉ q.seen := fun t => fresh (List.mem_reverse.mpr (List.mem_map_of_mem t))
      simp only [add, new, ↓reduceIte] at pref
      obtain ⟨tail,e⟩ := pref
      change q.seen ++ [y] ++ tail = all at e
      have id : all.idxOf y = q.seen.length := by
        rw [← e, List.append_assoc, List.idxOf_append]
        simp [new]
      simp only [key, List.length_reverse, List.length_map]
      exact congrArg ordinal id
  · contradiction

private theorem unique (size : all.length < 2 ^ 37) {xs : List α} (nd : xs.Nodup)
    (sub : xs ⊆ all) : (xs.map (key all)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.cons_subset] at sub
    refine List.nodup_cons.mpr ⟨?_, ih nd.2 sub.2⟩
    intro m
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp m
    have e := congrArg (decode x all) eq
    rw [inverse size x (sub.2 mem), inverse size x sub.1] at e
    exact nd.1 (e ▸ mem)

theorem Order.valid (o : Order root next reachable all)
    (fit : ∀ s, reachable s → (pack s).length + 3 ≤ width)
    (inj : ∀ s t, reachable s → reachable t → pack s = pack t → s = t) :
    (catalog root next ok pack width all).Valid := by
  constructor
  · constructor
    · exact unique o.size o.nodup (List.Subset.refl _)
    · simp [catalog, Nat.lt_trans o.size (show 2^37 < 2^60 by decide)]
    · intro k m
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
      have := (code o.size mem).1
      constructor <;> intro eq <;> rw [eq] at this <;> simp at this <;> omega
    · intro k m xs row
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
      simp only [catalog, inverse o.size root mem] at row
      split at row
      · cases row
        exact ⟨List.map_subset _ (o.closed _ mem), by simpa using o.bound.row _ (o.reach _ mem)⟩
      · contradiction
    · intro k m
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
      exact (code o.size mem).2
  · change [8] ⊆ all.map (key all)
    rw [← o.first]
    simp only [List.cons_subset]; exact ⟨List.mem_map_of_mem o.initial, List.nil_subset _⟩
  · change 1 < 2 ^ 24; decide
  · intro k m
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    simpa only [catalog, inverse o.size root mem] using fit _ (o.reach _ mem)
  · intro i mi j mj h
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mj
    simp only [catalog, inverse o.size root mx, inverse o.size root my] at h
    exact congrArg _ (inj _ _ (o.reach _ mx) (o.reach _ my) h)
  · exact ordinal_of_new o

/-- If the model's reachability is generated by its initial state and its
successors, a completed search returns one precisely on a safety violation. -/
theorem Order.safety (o : Order root next reachable all)
    (ind : ∀ p : α → Prop, p root →
      (∀ s, reachable s → p s → ∀ t ∈ next s, p t) → ∀ x, reachable x → p x)
    (valid : (catalog root next ok pack width all).Valid)
    (fuel : Nat) (room : all.length < fuel) :
    let u := catalog root next ok pack width all
    let result := Native.search u.rows fuel (start u.roots)
    result ≠ 0 ∧ (result ≠ 1 ↔ ∀ s, reachable s → ok s) := by
  let u := catalog root next ok pack width all
  have v : u.Valid := valid
  have enough : u.keys.length < fuel := by simpa [u,catalog]
  obtain ⟨nz,bad⟩ := complete v.valid v.initial fuel enough
  refine ⟨nz, ?_⟩
  change Native.search u.rows fuel (start u.roots) ≠ 1 ↔ _
  rw [Ne, bad]
  have holds (safe : ¬∃ k, Reach u.rows u.roots k ∧ u.rows k = none)
      (x : α) (m : x ∈ all) (h : Reach u.rows u.roots (key all x)) : ok x := by
    apply Classical.byContradiction
    intro fail
    exact safe ⟨_,h,by simp [u,catalog,inverse o.size root m,fail]⟩
  constructor
  · intro safe x hx
    have reach := ind (fun y => y ∈ all ∧ Reach u.rows u.roots (key all y))
      ⟨o.initial, .root (by simp [u,catalog,o.first])⟩ (by
        rintro s _ ⟨m,r⟩ t mem
        exact ⟨o.closed _ m mem, .step r
          (show u.rows (key all s) = some ((next s).map (key all)) by
            simp [u,catalog,inverse o.size root m,holds safe s m r]) (List.mem_map_of_mem mem)⟩) x hx
    exact holds safe _ reach.1 reach.2
  · rintro safe ⟨k,path,fail⟩
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp (path.mem_keys v.valid v.initial)
    simp [u,catalog,inverse o.size root mem,safe _ (o.reach _ mem)] at fail

private theorem drained (o : Order root next reachable all) {st : Fifo}
    (path : Visited (catalog root next ok pack width all).rows [8] st)
    (fuel : Nat) (log : Marks) :
    let out := runLog (catalog root next ok pack width all).rows fuel st log
    out.code ≠ 0 → out.code ≠ 1 → out.code = all.length + 2 ∧ out.bad = 0 := by
  induction fuel generalizing st log with
  | zero => simp [runLog]
  | succ f ih =>
    rcases st with ⟨seen, _ | ⟨x,rest⟩⟩
    · obtain ⟨⟨xs, _ | ⟨y,ys⟩⟩, d, _, eq⟩ := visited o path
      · cases d
        simp [repr] at eq
        simp [runLog,eq]
      · simp [repr] at eq
    · rw [runLog]
      split
      · simp
      · rename_i children row
        exact ih (.step path row) _

/-- The non-error return encodes the number of distinct reachable
snapshots, and clears the second (violation key) return register. -/
theorem Order.clean (o : Order root next reachable all) (fuel : Nat) :
    let u := catalog root next ok pack width all
    let out := logged u.rows fuel u.roots
    out.code ≠ 0 → out.code ≠ 1 → out.code = u.keys.length + 2 ∧ out.bad = 0 := by
  simp only [catalog, List.length_map]
  exact drained (ok := ok) (width := width) (pack := pack) o .start fuel _

end GenericLace.Native.Snapshots.Discovery
