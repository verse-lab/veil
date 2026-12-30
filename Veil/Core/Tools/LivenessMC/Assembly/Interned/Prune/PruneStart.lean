module

public import KeepMemory
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Recheck
open GenericLace.Native Std.ExtHashMap Lasso Stack

inductive Mark (stop gen : W) : W → Mem 64 → Mem 64 → Prop
  | done {m} : Mark stop gen stop m m
  | step {p q a b m out} (more : p ≠ stop) (src : Cell p q m) (status : Cell q a m)
      (tag : Cell (q+8) b (write m q 0))
      (rest : Mark stop gen (p+8) (write (write m q 0) (q+8) gen) out) : Mark stop gen p m out

variable {p q a b : W} {R : Mem 64 → Prop} {m : Mem 64}

private theorem set {addr v : W} (h : (wordAt addr v ⋆ R) m) (w : W) :
    (wordAt addr w ⋆ R) (write m addr w) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _

private theorem update (gen : W)
    (h : (wordAt p q ⋆ (wordAt q a ⋆ (wordAt (q+8) b ⋆ R))) m) :
    Cell p q m ∧ Cell q a m ∧ Cell (q+8) b (write m q 0) ∧
    (wordAt p q ⋆ (wordAt q 0 ⋆ (wordAt (q+8) gen ⋆ R))) (write (write m q 0) (q+8) gen) := by
  refine ⟨⟨_,h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_,h⟩, ?_⟩
  have post := set h 0
  rw [sep_comm_l _ (wordAt _ b), sep_comm_l _ (wordAt _ b)] at post
  refine ⟨⟨_,post⟩, ?_⟩
  simpa only [sep_comm_l, sep_assoc, sep_comm] using set post gen

variable {σ : Type u} [BEq σ] [LawfulBEq σ]

def enter (gen : W) (q : σ) (prior : σ → W) (x : σ) := if q == x then gen else prior x

def assign (gen : W) (prior : σ → W) (xs : List σ) : σ → W :=
  xs.foldl (fun f q => enter gen q f) prior

theorem assigned (gen : W) (prior : σ → W) (xs : List σ) (x : σ) :
    assign gen prior xs x = gen ↔ x ∈ xs ∨ prior x = gen := by
  induction xs generalizing prior with
  | nil => simp [assign]
  | cons q qs ih =>
    rw [show assign gen prior (q :: qs) = assign gen (enter gen q prior) qs from rfl, ih]
    by_cases h : q = x
    · simp [enter, h]
    · simp [enter, h, Ne.symm h]

def table (ptr : σ → W) (keys : List σ) (old tag : σ → W) (xs : List σ) (p : W) :=
  wordsAt p (xs.map ptr) ⋆ (statusAt ptr old xs ⋆ Keep.tags ptr tag keys)

private theorem more (p : W) (n : Nat) (h : (n+1)*8 < 2^64) : p ≠ endAt p (n+1) 8 := by
  intro eq
  have a : (0 : W) = .ofNat 64 ((n+1)*8) := by
    have := congrArg (fun w : W => w - p) eq
    simp only [endAt, BitVec.sub_self, BitVec.add_comm p, BitVec.add_sub_cancel] at this
    rw [BitVec.ofNat_mul]
    exact this
  have := congrArg BitVec.toNat a
  simp [Nat.mod_eq_of_lt h] at this

theorem mark (ptr : σ → W) (keys : List σ) (nd : keys.Nodup)
    (g : W) (old tag : σ → W) (xs : List σ) (sub : xs ⊆ keys)
    (size : xs.length * 8 < 2^64)
    (h : (table ptr keys old tag xs p ⋆ R) m) :
    ∃ out, Mark (endAt p xs.length 8) g p m out ∧
      (table ptr keys (fun _ => 0) (assign g tag xs) xs p ⋆ R) out := by
  induction xs generalizing p m tag R with
  | nil => exact ⟨m, by simp only [List.length_nil, show endAt p 0 8 = p by simp [endAt]]; exact .done, h⟩
  | cons x xs ih =>
    have inside : x ∈ keys := sub List.mem_cons_self
    have tail : xs ⊆ keys := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨F, eq, up⟩ := focus (g := enter g x tag) (f := tag) nd inside (fun v => ptr v + 8)
      (fun y hy => by simp [enter, hy])
    let region := wordsAt (p+8) (xs.map ptr) ⋆ (statusAt ptr old xs ⋆ (F ⋆ R))
    have state : (wordAt p (ptr x) ⋆ (wordAt (ptr x) (old x) ⋆
        (wordAt (ptr x+8) (tag x) ⋆ region))) m := by
      simpa only [region, table, List.map_cons, wordsAt, statusAt, Keep.tags, eq,
        sep_assoc, sep_comm, sep_comm_l] using h
    obtain ⟨src, cell, next, post⟩ := update g state
    have tag_x : enter g x tag x = g := by simp [enter]
    let saved := wordAt p (ptr x) ⋆ (wordAt (ptr x) 0 ⋆ R)
    rw [List.length_cons] at size
    obtain ⟨out, rest, done⟩ := ih (R := saved) (p := p+8) (tag := enter g x tag) (m := _) tail
      (by omega) (by
        simpa only [table, saved, region, Keep.tags, up, tag_x, sep_assoc, sep_comm, sep_comm_l] using post)
    rw [List.length_cons]
    refine ⟨out, .step (more p xs.length size) src cell next ?_, ?_⟩
    · rwa [endAt_succ]
    · simpa only [table, saved, assign, List.foldl_cons, List.map_cons, wordsAt, statusAt,
        sep_comm, sep_comm_l, sep_assoc] using done

variable [Hashable σ]

theorem membership (c : Candidate σ) (g : W) (tag : σ → W) (x : σ) (unused : tag x ≠ g) :
    assign g tag c.states.toList x = g ↔ c.states.contains x = true := by
  rw [assigned, Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, or_iff_left unused]

end GenericLasso.Interned.Recheck

namespace GenericLasso.Interned.Recheck
open GenericLace.Native Std.ExtHashMap Lasso Stack

def fields (ctx batch base stop root last committed : W) :=
  wordAt (batch+24) base ⋆ (wordAt (batch+32) stop ⋆
    (wordAt (ctx+8) root ⋆ (wordAt (ctx+16) last ⋆ wordAt (ctx+136) committed)))

theorem beginPass {ctx batch base stop root last old : W} {R : Mem 64 → Prop} {m : Mem 64}
    (regions : W) (h : (fields ctx batch base stop root last old ⋆ R) m) :
    let m₁ := write m (ctx+8) base
    let m₂ := write m₁ (ctx+16) stop
    Cell (batch+24) base m ∧ Cell (batch+32) stop m ∧
    Cell (ctx+8) root m ∧ Cell (ctx+16) last m₁ ∧ Cell (ctx+136) old m₂ ∧
    (fields ctx batch base stop base stop regions ⋆ R) (write m₂ (ctx+136) regions) := by
  simp only [fields, sep_assoc] at h ⊢
  refine ⟨⟨_,h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_,h⟩, ?_⟩
  repeat rw [sep_comm_l _ (wordAt _ root)] at h
  refine ⟨⟨_,h⟩, ?_⟩
  have a := set h base
  repeat rw [sep_comm_l _ (wordAt _ last)] at a
  refine ⟨⟨_,a⟩, ?_⟩
  have b := set a stop
  repeat rw [sep_comm_l _ (wordAt _ old)] at b
  refine ⟨⟨_,b⟩, ?_⟩
  simpa only [sep_comm_l, sep_assoc, sep_comm] using set b regions

end GenericLasso.Interned.Recheck
