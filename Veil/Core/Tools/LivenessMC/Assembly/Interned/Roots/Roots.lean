module

public import Stack
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Roots
open GenericLace.Native Std.ExtHashMap Lasso

/-- Cursor just past the selected root, or at the end if none was fresh. -/
def next (p : W) : List (W × W) → W × Option W
  | [] => (p, none)
  | (key, tag) :: xs => if tag = 0 then (p + 8, some key) else next (p + 8) xs

def cursor (ctx p stop : W) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  wordAt (ctx + 8) p ⋆ (wordAt (ctx + 16) stop ⋆ R)

/-- The pointers are read-only and can repeat. The pass owns the root
cursor separately. A list can be empty, including after skipping known roots. -/
def Readable (ctx stop : W) (R : Mem 64 → Prop) : W → List (W × W) → Prop
  | p, [] => p = stop
  | p, (key, tag) :: xs =>
    p ≠ stop ∧ (∀ m, cursor ctx p stop R m → Cell p key m) ∧
    (∀ m, cursor ctx (p+8) stop R m → Cell key tag m) ∧
    Readable ctx stop R (p+8) xs

theorem advance {ctx p stop : W} {R : Mem 64 → Prop} {m : Mem 64}
    (mem : cursor ctx p stop R m) :
    Cell (ctx+8) p m ∧ Cell (ctx+16) stop m ∧
    cursor ctx (p+8) stop R (write m (ctx+8) (p+8)) := by
  unfold cursor at *
  refine ⟨⟨_, mem⟩, ?_, Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ _⟩
  rw [sep_comm_l] at mem
  exact ⟨_, mem⟩

variable {σ : Type u} [BEq σ] [Hashable σ]

def encode (a : StreettAuxF σ) (ptr : σ → W) (roots : List σ) : List (W × W) :=
  roots.map fun q => (ptr q, Stack.status a.liveIndex a.dead q)

def choose (a : StreettAuxF σ) : List σ → Option σ
  | [] => none
  | q :: qs =>
    match liveStatusOfP a.liveIndex a.dead q with
    | .unknown => some q
    | _ => choose a qs

theorem agrees (a : StreettAuxF σ) (ptr : σ → W) (roots : List σ)
    (bound : ∀ (q : σ) (j : Nat), a.liveIndex[q]? = some j → j + 1 < 2 ^ 63) (p : W) :
    (next p (encode a ptr roots)).2 = (choose a roots).map ptr := by
  induction roots generalizing p with
  | nil => rfl
  | cons q qs ih =>
    rw [choose, encode, List.map_cons, next, Stack.status, liveStatusOfP]
    cases h : a.liveIndex[q]? with
    | none =>
      cases a.dead.contains q
      · rfl
      · exact ih (p+8)
    | some j =>
      have nz : BitVec.ofNat 64 j + 1 ≠ 0 := by
        have := bound _ _ h
        simp [← BitVec.toNat_inj, BitVec.toNat_add]
        omega
      simp only [ite_eq_right nz]
      exact ih (p+8)

end GenericLasso.Interned.Roots
