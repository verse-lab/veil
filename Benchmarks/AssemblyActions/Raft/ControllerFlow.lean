module

public import Controller
public import Kraken.Layout

@[expose] public section

namespace RaftController
open GenericLace.Native

inductive ReturnSlots where
  | none
  | one (x : Nat)
  | two (x y : Nat)
  deriving Repr

inductive Command where
  | label (name : Kraken.Label)
  | jump (name : Kraken.Label)
  | branch (a b : Expr) (sign take : Bool) (name shadow : Kraken.Label)
  | assign (slot : Nat) (val : Expr)
  | poke (base : Expr) (off : Nat) (val : Expr)
  | alloc (dst free limit : Nat) (words : Expr)
  | span (cursor total : Nat) (start words : Expr)
  | copy (dst src count : Expr) (top exit : Kraken.Label)
  | call (name : Kraken.Label) (args : List Expr) (results : ReturnSlots)
  deriving Repr

def fitArgs (i : Nat) : List Expr → Bool
  | [] => true
  | e :: es => e.fits i && fitArgs (i+1) es

def Command.fits : Command → Bool
  | .branch a b .. => a.fits 0 && b.fits 1
  | .assign _ x => x.fits 0
  | .poke a _ x => a.fits 2 && x.fits 0
  | .alloc _ _ _ n => n.fits 1
  | .span _ _ a n => a.fits 1 && n.fits 2
  | .copy d s n .. => d.fits 0 && s.fits 1 && n.fits 2
  | .call _ args _ => args.length ≤ 6 && fitArgs 0 args
  | _ => true

def branchOn (sign take : Bool) (x y : W) : Bool :=
  (if sign then (x - y).msb else x == y) == take

end RaftController
