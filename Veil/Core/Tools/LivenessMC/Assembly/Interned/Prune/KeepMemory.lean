module

public import Keep
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Keep
open GenericLace.Native Std.ExtHashMap Lasso Stack

/-- Each iteration reads the membership tag next to its target's DFS
status. A tag mismatch consumes no output space. -/
inductive Copy (gen : W) : W → Nat → W → W → Mem 64 → Nat → Mem 64 → Prop
  | done {p d l m} : Copy gen p 0 d l m 0 m
  | skip {p d l m n k out t a}
      (src : Cell p t m) (tag : Cell (t+8) a m) (miss : a ≠ gen)
      (rest : Copy gen (p+24) n d l m k out) : Copy gen p (n+1) d l m k out
  | keep {p d l m n k out t b j u v w}
      (src : Cell p t m) (tag : Cell (t+8) gen m) (bits : Cell (p+8) b m)
      (marks : Cell (p+16) j m) (dst : Cell d u m)
      (dstBits : Cell (d+8) v (write m d t)) (dstMarks : Cell l w (write (write m d t) (d+8) b))
      (rest : Copy gen (p+24) n (d+16) (l+8) (write (write (write m d t) (d+8) b) l j) k out) :
      Copy gen p (n+1) d l m (k+1) out

def slot (p t b j : W) := wordAt p t ⋆ (wordAt (p+8) b ⋆ wordAt (p+16) j)

def gap (d l : W) (x : W × W × W) :=
  wordAt d x.1 ⋆ (wordAt (d+8) x.2.1 ⋆ wordAt l x.2.2)

def spare (d l : W) : List (W × W × W) → Mem 64 → Prop
  | [] => emp
  | x :: xs => gap d l x ⋆ spare (d+16) (l+8) xs

variable {σ : Type u} (ptr : σ → W) (opts : Bool)

def raw (p : W) : List (Item σ) → Mem 64 → Prop
  | [] => emp
  | x :: xs => slot p (ptr x.target) (.ofNat 64 (pair opts x).2) (mask x) ⋆ raw (p+24) xs

variable {p d l t b j : W} {R : Mem 64 → Prop} {m : Mem 64}

private theorem read (h : (slot p t b j ⋆ R) m) :
    Cell p t m ∧ Cell (p+8) b m ∧ Cell (p+16) j m := by
  simp only [slot, sep_assoc] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_, h⟩, ?_⟩
  rw [sep_comm_l _ (wordAt _ j), sep_comm_l _ (wordAt _ j)] at h
  exact ⟨_,h⟩

private theorem store {a v : W} (h : (wordAt a v ⋆ R) m) (b : W) :
    (wordAt a b ⋆ R) (write m a b) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _

private theorem fill (t b j : W) {x : W × W × W} (h : (gap d l x ⋆ R) m) :
    let m₁ := write m d t
    let m₂ := write m₁ (d+8) b
    Cell d x.1 m ∧ Cell (d+8) x.2.1 m₁ ∧ Cell l x.2.2 m₂ ∧
       (gap d l (t,b,j) ⋆ R) (write m₂ l j) := by
  simp only [gap, sep_assoc] at h ⊢
  refine ⟨⟨_, h⟩, ?_⟩
  have h₁ := store h t
  rw [sep_comm_l] at h₁
  refine ⟨⟨_, h₁⟩, ?_⟩
  have h₂ := store h₁ b
  rw [sep_comm_l _ (wordAt l _), sep_comm_l _ (wordAt l _)] at h₂
  refine ⟨⟨_, h₂⟩, ?_⟩
  simpa only [sep_assoc, sep_comm, sep_comm_l] using store h₂ j

def tags (tag : σ → W) (keys : List σ) := statusAt (fun q => ptr q + 8) tag keys

def free (d l : W) (slots : List (W × W × W)) (k : Nat) :=
  spare (endAt d k 16) (endAt l k 8) (slots.drop k)

private theorem out_cons (d l : W) (x : Item σ) (xs : List (Item σ)) :
    output ptr opts d l (x::xs) =
      gap d l (ptr x.target, .ofNat 64 (pair opts x).2, mask x) ⋆ output ptr opts (d+16) (l+8) xs := by
  simp only [output, List.map_cons, pair, Scan.packed, wordsAt, gap, sep_assoc]
  ac_rfl

theorem copy (keys : List σ) (nd : keys.Nodup) (gen : W) (tag : σ → W) (member : σ → Bool)
    (test : ∀ q ∈ keys, tag q = gen ↔ member q = true)
    (xs : List (Item σ)) (slots : List (W × W × W)) (covered : ∀ x ∈ xs, x.target ∈ keys)
    (room : (select member xs).length ≤ slots.length)
    (h : (raw ptr opts p xs ⋆ (tags ptr tag keys ⋆ (spare d l slots ⋆ R))) m) :
    let ys := select member xs
    ∃ out, Copy gen p xs.length d l m ys.length out ∧
      (output ptr opts d l ys ⋆ (free d l slots ys.length ⋆
        (raw ptr opts p xs ⋆ (tags ptr tag keys ⋆ R)))) out := by
  induction xs generalizing p d l m R slots with
  | nil =>
    refine ⟨m, .done, ?_⟩
    have end0 (b stride : W) : endAt b 0 stride = b := by simp [endAt]
    simpa only [select, List.filter_nil, output, List.map_nil, Scan.packed, wordsAt, free,
      List.length_nil, end0, List.drop_zero,
      raw, emp_sep, sep_assoc, sep_comm, sep_comm_l] using h
  | cons x xs ih =>
    have inside := covered x List.mem_cons_self
    have tail : ∀ y ∈ xs, y.target ∈ keys := fun y hy => covered y (List.mem_cons_of_mem _ hy)
    rw [raw, sep_assoc] at h
    obtain ⟨src,bits,marks⟩ := read h
    have flag : Cell (ptr x.target+8) (tag x.target) m := by
      obtain ⟨F, eq, _⟩ := Stack.focus (f := tag) (g := tag) nd inside (fun t => ptr t + 8)
        (fun _ _ => rfl)
      rw [sep_comm_l _ (tags _ _ _), sep_comm_l _ (tags _ _ _), tags, eq, sep_assoc] at h
      exact ⟨_, h⟩
    let one := slot p (ptr x.target) (.ofNat 64 (pair opts x).2) (mask x)
    by_cases keep : member x.target = true
    · have kept : select member (x :: xs) = x :: select member xs := by simp [select, keep]
      rw [kept, List.length_cons] at room
      cases slots with
      | nil => simp at room
      | cons s slots =>
        rw [spare, sep_assoc (gap _ _ _)] at h
        repeat rw [sep_comm_l _ (gap _ _ _)] at h
        obtain ⟨e, b, j, post⟩ := fill (ptr x.target) (.ofNat 64 (pair opts x).2) (mask x) h
        let now := gap d l (ptr x.target, .ofNat 64 (pair opts x).2, mask x)
        obtain ⟨out, rest, done⟩ := ih (R := now ⋆ (one ⋆ R)) (p := p+24) (d := d+16) (l := l+8)
          slots tail (Nat.le_of_succ_le_succ room) (m := _) (by
            simpa only [now, one, sep_assoc, sep_comm, sep_comm_l] using post)
        simp only [kept, List.length_cons]
        refine ⟨out, .keep src ((test _ inside).mpr keep ▸ flag) bits marks e b j rest, ?_⟩
        rw [out_cons, raw, free, List.drop_succ_cons, endAt_succ, endAt_succ]
        simpa only [now, one, free, sep_assoc, sep_comm, sep_comm_l] using done
    · have skip : select member (x :: xs) = select member xs := by simp [select, keep]
      rw [skip] at room
      obtain ⟨out, rest, done⟩ := ih (R := one ⋆ R) (p := p+24) (d := d) (l := l)
        slots tail room (m := m) (by simpa only [one, sep_assoc, sep_comm, sep_comm_l] using h)
      simp only [skip, List.length_cons]
      refine ⟨out, .skip src flag (mt (test _ inside).mp keep) rest, ?_⟩
      rw [raw]
      simpa only [one, sep_assoc, sep_comm, sep_comm_l] using done

end GenericLasso.Interned.Keep
