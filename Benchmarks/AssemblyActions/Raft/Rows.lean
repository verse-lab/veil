module

public import Driver

/-! A cache-line row for every server. A zero collection reference means the
empty value, a zero commit index, or the pair of replication rows 1 and 0.
A nonzero reference shares the corresponding immutable backing row. -/

@[expose] public section

namespace RaftRows
open GenericLace.Native

structure Row where
  role : W
  term : W
  vote : W
  sent : W
  grants : W
  voterLog : W
  commit : W
  replication : W

inductive Op where
  | restart
  | timeout

def Op.tag : Op → W
  | .restart => 0
  | .timeout => 1

def Op.enabled : Op → Row → Bool
  | .restart, _ => true
  | .timeout, x => x.role != 2

def Op.successor : Op → Row → Row
  | .restart, x => ⟨0, x.term, x.vote, 0, 0, 0, 0, 0⟩
  | .timeout, x => ⟨1, x.term+1, 0, 0, 0, 0, x.commit, x.replication⟩

structure Table (n : Nat) where
  includeLogs : W
  rows : Fin n → Row

variable {n : Nat}

def change (t : Table n) (i : Fin n) (row : Row) : Table n :=
  ⟨1, fun j => if i = j then row else t.rows j⟩

def step (op : Op) (t : Table n) (i : Fin n) : W × Table n :=
  if op.enabled (t.rows i) then (1, change t i (op.successor (t.rows i))) else (0, t)

end RaftRows
