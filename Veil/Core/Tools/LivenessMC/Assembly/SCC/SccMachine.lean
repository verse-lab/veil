module

public import Packed

@[expose] public section

namespace GenericLasso.SCC
open GenericLace.Native GenericLasso.Packed Std.ExtHashMap

structure Reg where
  b : W
  v : W
  t : W
  n : W
  a : W
  i : W
  j : W
  x : W
  y : W

def addr (b k off : W) : W := b + (k <<< 3) + off

inductive Op where
  | calc (f : Reg → Reg)
  | branch (test : Reg → Prop) [dec : ∀ r, Decidable (test r)] (target : Nat)
  | jump (target : Nat)
  | load (p : Reg → W) (f : Reg → W → Reg)
  | store (p val : Reg → W)
  | edge
  | ret

structure CPU (S : Type) where
  step : S → (S → Prop) → Prop
  atOp : Nat → Reg → Mem 64 → S → Prop
  exit : W → W → Mem 64 → S → Prop

variable {S : Type}

def Sim (d : CPU S) (edges : Edges) (pc : Nat) (op : Op) (I : Mem 64 → Prop := emp) : Prop :=
  match op with
  | .calc f => ∀ r m s, d.atOp pc r m s → Eventually d.step (d.atOp (pc+1) (f r) m) s
  | @Op.branch test _dec target => ∀ r m s, d.atOp pc r m s →
      Eventually d.step (d.atOp (if test r then target else pc+1) r m) s
  | .jump target => ∀ r m s, d.atOp pc r m s → Eventually d.step (d.atOp target r m) s
  | .load p f => ∀ r m s w, d.atOp pc r m s → Cell (p r) w m →
      Eventually d.step (d.atOp (pc+1) (f r w) m) s
  | .store p val => ∀ r m s w, d.atOp pc r m s → Cell (p r) w m →
      Eventually d.step (d.atOp (pc+1) r (m.storeInt (p r) 8 (val r).toInt)) s
  | .edge => ∀ r m s, d.atOp pc r m s →
      ∀ F, (F ⋆ I) m →
        Eventually d.step (fun u => ∃ m', d.atOp (pc+1) {r with x := edges r.x r.y, y := 0} m' u ∧
          (F ⋆ I) m') s
  | .ret => ∀ r m s, d.atOp pc r m s → Eventually d.step (d.exit r.v r.t m) s

def Implements (d : CPU S) (edges : Edges) (program : List Op) (I : Mem 64 → Prop := emp) : Prop :=
  ∀ pc op, program[pc]? = some op → Sim d edges pc op I

def ValidFrom (d : CPU S) (edges : Edges) (pc : Nat) (ops : List Op) (I : Mem 64 → Prop) : Prop :=
  ∀ i op, ops[i]? = some op → Sim d edges (pc+i) op I

variable {I : Mem 64 → Prop} {d : CPU S} {edges : Edges} {pc : Nat} {op : Op} {ops : List Op}

theorem checked_cons (hd : Sim d edges pc op I) (tl : ValidFrom d edges (pc+1) ops I) :
    ValidFrom d edges pc (op::ops) I := by
  rintro (_|i) q h
  · cases Option.some.inj h
    exact hd
  · rw [show pc+(i+1)=pc+1+i by omega]
    exact tl i q h

theorem checked_nil : ValidFrom d edges pc [] I := by intro i q h; simp at h

theorem implements_of_valid (h : ValidFrom d edges 0 ops I) : Implements d edges ops I := by
  intro i q hi
  simpa using h i q hi

end GenericLasso.SCC
