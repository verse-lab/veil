module

public import Region
public import Restore
import all Kraken.Separation

/-! The retained expansion buffer never stores a target's live position.
The layout records only status pointers and edge bits. The status table
at closure supplies the current positions, including repeated targets. -/

@[expose] public section

namespace GenericLasso.Interned.Scan
open GenericLace.Native Std.ExtHashMap Lasso Stack Flush

variable {σ : Type u}

def pairs (ss : Array σ) (os : Array Nat) (k : Nat) : List (σ × Nat) :=
  if h : k < ss.size then (ss[k], os[k]?.getD 0) :: pairs ss os (k+1)
  else []
termination_by ss.size - k

def buffer (ss : Array (Array σ)) (os : Array (Array Nat)) (lo : Nat) : List (σ × Nat) :=
  if h : lo < ss.size then pairs ss[lo] (os[lo]?.getD #[]) 0 ++ buffer ss os (lo+1)
  else []
termination_by ss.size - lo

def packed (ptr : σ → W) : W → List (σ × Nat) → Mem 64 → Prop
  | _, [] => emp
  | p, (q,b) :: xs => wordAt p (ptr q) ⋆
      (wordAt (p+8) (.ofNat 64 b) ⋆ packed ptr (p+16) xs)

variable [BEq σ] [Hashable σ]

def load (idx : Std.HashMap σ Nat) (e : σ × Nat) : Edge :=
  ⟨(idx[e.1]?.map (·+1)).getD 0, e.2⟩

private theorem load_row (idx : Std.HashMap σ Nat) (ss : Array σ) (os : Array Nat) (k : Nat) :
    (pairs ss os k).map (load idx) = row idx ss os k := by
  induction k using pairs.induct (ss := ss) with
  | case1 i h ih =>
    rw [pairs, dite_eq_left h, List.map_cons, row, dite_eq_left h, ih]
    rfl
  | case2 i h => rw [pairs, dite_eq_right h, row, dite_eq_right h]; rfl

theorem load_buffer (idx : Std.HashMap σ Nat) (ss : Array (Array σ)) (os : Array (Array Nat))
    (lo : Nat) : (buffer ss os lo).map (load idx) = records idx ss os lo := by
  induction lo using buffer.induct (ss := ss) with
  | case1 i h ih =>
    rw [buffer, dite_eq_left h, List.map_append, load_row, records, dite_eq_left h, ih]
  | case2 i h => rw [buffer, dite_eq_right h, records, dite_eq_right h]; rfl

private theorem read_buffer {keys : List σ} (nd : keys.Nodup) {idx : Std.HashMap σ Nat}
    (bounded : ∀ (q : σ) (i : Nat), idx[q]? = some i → i+1 < 2^63)
    {ptr : σ → W} {dead : Std.HashSet σ} {p : W} {xs : List (σ × Nat)}
    (cover : ∀ e ∈ xs, e.1 ∈ keys) (small : ∀ e ∈ xs, e.2 < 2^64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (mem : (packed ptr p xs ⋆ (statusAt ptr (status idx dead) keys ⋆ R)) m) :
    Readable m p (xs.map (load idx)) := by
  induction xs generalizing p R with
  | nil => exact True.intro
  | cons e xs ih =>
    rcases e with ⟨q,b⟩
    rw [List.map_cons, Readable]
    have key := cover (q,b) List.mem_cons_self
    obtain ⟨F, eq, _⟩ := focus (f := status idx dead) (g := status idx dead)
      nd key ptr (fun _ _ => rfl)
    refine ⟨ptr q, status idx dead q, ?_, ?_, ?_, ?_, small _ List.mem_cons_self, ?_⟩
    · rw [packed, sep_assoc] at mem
      exact ⟨_, mem⟩
    · rw [packed, sep_assoc, sep_comm_l, sep_assoc] at mem
      exact ⟨_, mem⟩
    · rw [sep_comm_l, eq, sep_assoc] at mem
      exact ⟨_, mem⟩
    · simp only [load, Status, status]
      cases h : idx[q]? with
      | none =>
        by_cases hd : q ∈ dead <;> simp [hd]
      | some j =>
        refine ⟨bounded q j h, Or.inl ?_⟩
        simp [BitVec.ofNat_add]
    · rw [packed, sep_assoc, sep_comm_l, sep_assoc, sep_comm_l, sep_comm_l _ (statusAt _ _ _),
        sep_comm_l _ (statusAt _ _ _)] at mem
      exact ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
        (fun x hx => small x (List.mem_cons_of_mem _ hx)) mem

theorem readable {keys : List σ} (nd : keys.Nodup) (l : Layout σ) (a : StreettAuxF σ)
    (lo : Nat) (p : W)
    (bounded : ∀ (q : σ) (i : Nat), a.liveIndex[q]? = some i → i+1 < 2^63)
    (cover : ∀ e ∈ buffer a.liveSuccs a.liveOpts lo, e.1 ∈ keys)
    (small : ∀ e ∈ records a.liveIndex a.liveSuccs a.liveOpts lo, e.bits < 2^64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (mem : (packed l.ptr p (buffer a.liveSuccs a.liveOpts lo) ⋆ (liveBefore l keys a ⋆ R)) m) :
    Readable m p (records a.liveIndex a.liveSuccs a.liveOpts lo) := by
  rw [← load_buffer] at small ⊢
  rw [liveBefore, region, sep_assoc] at mem
  exact read_buffer nd bounded cover
    (fun e he => small (load _ e) (List.mem_map_of_mem he)) mem

end GenericLasso.Interned.Scan

namespace GenericLasso.Interned.Scan
open GenericLace.Native Std.ExtHashMap Lasso Stack Flush

variable {σ : Type u} [BEq σ] [Hashable σ]

def inputsAt (ctx : W) (n : Nat) (ptr : σ → W) (p : W) (xs : List (σ × Nat)) :
    Mem 64 → Prop :=
  wordAt (ctx+120) (.ofNat 64 n) ⋆
    (wordAt (ctx+144) (.ofNat 64 ((1 <<< n) - 1)) ⋆ packed ptr p xs)

/-- The scan's entire load footprint follows from the same memory that
the flush uses, plus the two option counts and the packed edge slice.
No separate hypothesis about future machine loads is required. -/
theorem retained_region {keys : List σ} (nd : keys.Nodup) (l : Layout σ) (a : StreettAuxF σ)
    (lo n : Nat) (ctx frame base next stop : W) (current saved : Cursors)
    (bounded : ∀ (q : σ) (i : Nat), a.liveIndex[q]? = some i → i+1 < 2^63)
    (cover : ∀ e ∈ buffer a.liveSuccs a.liveOpts lo, e.1 ∈ keys)
    (small : ∀ e ∈ records a.liveIndex a.liveSuccs a.liveOpts lo, e.bits < 2^64)
    (endPtr : current.edges = saved.edges +
      .ofNat 64 ((buffer a.liveSuccs a.liveOpts lo).length * 16))
    {property R : Mem 64 → Prop} {m : Mem 64}
    (mem : (property ⋆ (liveBefore l keys a ⋆ (limits ctx frame next stop ⋆
        (cursorsAt ctx frame base (.ofNat 64 a.live.size) (.ofNat 64 lo) current saved ⋆
          (inputsAt ctx n l.ptr saved.edges (buffer a.liveSuccs a.liveOpts lo) ⋆ R))))) m) :
    Region ctx frame saved.edges lo n (records a.liveIndex a.liveSuccs a.liveOpts lo) m := by
  have gather (A B C D E : Mem 64 → Prop) :
      A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ R)))) = D ⋆ (E ⋆ (B ⋆ (A ⋆ (C ⋆ R)))) := by
    rw [sep_comm_l A B, sep_comm_l C D, sep_comm_l A D, sep_comm_l B D,
        sep_comm_l C E, sep_comm_l A E, sep_comm_l B E]
  rw [gather] at mem
  rw [Region, ← load_buffer a.liveIndex, List.length_map, ← endPtr, load_buffer]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cursorsAt, sep_assoc, sep_comm_l, sep_assoc, copyAt, sep_assoc, sep_comm_l] at mem
    exact ⟨_, mem⟩
  · rw [cursorsAt, sep_assoc, sep_comm_l, sep_assoc, copyAt, sep_assoc] at mem
    exact ⟨_, mem⟩
  · rw [cursorsAt, sep_assoc, copyAt, sep_assoc, sep_comm_l] at mem
    exact ⟨_, mem⟩
  · rw [sep_comm_l, inputsAt, sep_assoc, sep_comm_l, sep_assoc] at mem
    exact ⟨_, mem⟩
  · rw [sep_comm_l, inputsAt, sep_assoc] at mem
    exact ⟨_, mem⟩
  · rw [sep_comm_l, inputsAt, sep_assoc, sep_comm_l, sep_assoc, sep_comm_l,
        sep_comm_l _ (liveBefore _ _ _), sep_comm_l _ (liveBefore _ _ _),
        sep_comm_l _ (liveBefore _ _ _)] at mem
    exact readable nd l a lo saved.edges bounded cover small mem

end GenericLasso.Interned.Scan
