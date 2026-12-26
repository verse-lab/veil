module

public import Veil

@[expose] public section
namespace NestedNatCounterexampleHelper

@[veil_decl] structure Gate where
  active : Nat
  closed : Bool
  signaled : Bool
  failed : Bool
deriving BEq, Inhabited, Repr

def initial : Gate := ⟨0, false, false, false⟩

def tryEnter (s : Gate) : Gate :=
  if s.closed then s else { s with active := s.active + 1 }

def complete (s : Gate) (failed : Bool) : Gate :=
  { s with
    active := s.active - 1
    signaled := s.closed && s.active == 1
    failed := s.failed || failed }

def close (s : Gate) : Gate :=
  { s with closed := true, signaled := s.active == 0 }

end NestedNatCounterexampleHelper
