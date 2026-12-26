module

public import Driver

@[expose] public section

namespace RaftController
open GenericLace.Native

/- Expressions in the Raft provider refer to bytes, including stack-free
   local slots in the model context. Register allocation is a separate
   lowering step. All arithmetic has the machine's 64-bit semantics. -/
inductive Expr where
  | runtime
  | const (x : Nat)
  | slot (off : Nat)
  | load (base : Expr) (off : Nat)
  | plus (x : Expr) (k : Nat)
  | minus (x : Expr) (k : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | double (x : Expr)
  | shl (x : Expr) (k : Nat)
  | shr (x : Expr) (k : Nat)
  deriving Repr

abbrev word (n : Nat) : W := BitVec.ofNat 64 n

/-- A memory read requires an owned initialized cell. There are no
    assumptions about aliasing between the read-only input expressions. -/
inductive Eval (runtime context : W) (m : Mem 64) : Expr → W → Prop where
  | runtimeVal : Eval runtime context m .runtime runtime
  | const {n} : Eval runtime context m (.const n) (word n)
  | slot {off x} (cell : Cell (context + word off) x m) : Eval runtime context m (.slot off) x
  | load {a p off x} (base : Eval runtime context m a p) (cell : Cell (p + word off) x m) :
      Eval runtime context m (.load a off) x
  | plus {a x k} (left : Eval runtime context m a x) :
      Eval runtime context m (.plus a k) (x + word k)
  | minus {a x k} (left : Eval runtime context m a x) :
      Eval runtime context m (.minus a k) (x - word k)
  | add {a b x y} (left : Eval runtime context m a x) (right : Eval runtime context m b y) :
      Eval runtime context m (.add a b) (x + y)
  | sub {a b x y} (left : Eval runtime context m a x) (right : Eval runtime context m b y) :
      Eval runtime context m (.sub a b) (x - y)
  | double {a x} (left : Eval runtime context m a x) :
      Eval runtime context m (.double a) (x + x)
  | shl {a x k} (left : Eval runtime context m a x) :
      Eval runtime context m (.shl a k) (x <<< k)
  | shr {a x k} (left : Eval runtime context m a x) :
      Eval runtime context m (.shr a k) (x >>> k)

/-- Check the stack of temporary registers and the immediate operands
    used by both lowerings. The proof consumes this once for the image. -/
def Expr.fits (i : Nat) : Expr → Bool
  | .runtime => i < 7
  | .const n => i < 7 && n < 65536
  | .slot _ => i < 7
  | .load a _ => a.fits i
  | .plus a _ | .minus a _ | .double a => a.fits i
  | .add a b | .sub a b => a.fits i && b.fits (i+1)
  | .shl a k | .shr a k => a.fits i && (0 < k && k < 64)

theorem Expr.bound {e : Expr} {i : Nat} (h : e.fits i = true) : i < 7 := by
  induction e <;> simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h <;> grind

end RaftController
