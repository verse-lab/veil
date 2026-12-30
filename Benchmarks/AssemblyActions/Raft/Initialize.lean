module

public import RowsMemory
public import Commit
import all Kraken.Separation

/-! A snapshot starts with a 64-byte header followed by one 64-byte
RaftRows.Row per server. Initializing a header and initializing a server
use the same bit pattern, so a single loop suffices. -/

@[expose] public section

namespace RaftInitialize
open GenericLace.Native Std.ExtHashMap RaftRows

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def blank : Row := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

def blocks (base : W) : List Row → Mem 64 → Prop
  | [] => emp
  | x :: xs => rowAt base x ⋆ blocks (base + 64) xs

inductive Writes : W → Nat → Mem 64 → Mem 64 → Prop
  | done {p m} : Writes p 0 m m
  | more {p m k out} {x : Row}
      (a : Cell p x.role m)
      (b : Cell (p+8) x.term (write m p 0))
      (c : Cell (p+16) x.vote (write (write m p 0) (p+8) 1))
      (d : Cell (p+24) x.sent (write (write (write m p 0) (p+8) 1) (p+16) 0))
      (e : Cell (p+32) x.grants (write (write (write (write m p 0) (p+8) 1) (p+16) 0) (p+24) 0))
      (f : Cell (p+40) x.voterLog (write (write (write (write (write m p 0) (p+8) 1) (p+16) 0)
          (p+24) 0) (p+32) 0))
      (g : Cell (p+48) x.commit (write (write (write (write (write (write m p 0) (p+8) 1) (p+16) 0)
          (p+24) 0) (p+32) 0) (p+40) 0))
      (h : Cell (p+56) x.replication (write (write (write (write (write (write (write m p 0)
          (p+8) 1) (p+16) 0) (p+24) 0) (p+32) 0) (p+40) 0) (p+48) 0))
      (tail : Writes (p+64) k (write (write (write (write (write (write (write (write m p 0)
          (p+8) 1) (p+16) 0) (p+24) 0) (p+32) 0) (p+40) 0) (p+48) 0) (p+56) 0) out) :
      Writes p (k+1) m out

private theorem put (v : W) {a u : W} {R : Mem 64 → Prop} {m : Mem 64} (h : (wordAt a u ⋆ R) m) :
    Cell a u m ∧ (wordAt a v ⋆ R) (write m a v) :=
  ⟨⟨_, h⟩, Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _⟩

theorem fillBlocks (p : W) (old : List Row) (R : Mem 64 → Prop)
    (m : Mem 64) (mem : (blocks p old ⋆ R) m) :
    ∃ out, Writes p old.length m out ∧ (blocks p (List.replicate old.length blank) ⋆ R) out := by
  induction old generalizing p R m with
  | nil => exact ⟨m, .done, mem⟩
  | cons x xs ih =>
    have regroup : rowAt p x =
        wordAt p x.role ⋆ (wordAt (p+8) x.term ⋆ (wordAt (p+16) x.vote ⋆
          (wordAt (p+24) x.sent ⋆ (wordAt (p+32) x.grants ⋆ (wordAt (p+40) x.voterLog ⋆
            (wordAt (p+48) x.commit ⋆ wordAt (p+56) x.replication)))))) := by
      simp only [rowAt, sep_assoc]
    rw [blocks, sep_assoc, regroup, sep_assoc] at mem
    obtain ⟨a, mem⟩ := put 0 mem
    rw [sep_comm_l, sep_assoc] at mem
    obtain ⟨b, mem⟩ := put 1 mem
    rw [sep_comm_l, sep_assoc] at mem
    obtain ⟨c, mem⟩ := put 0 mem
    rw [sep_comm_l, sep_assoc] at mem
    obtain ⟨d, mem⟩ := put 0 mem
    rw [sep_comm_l, sep_assoc] at mem
    obtain ⟨e, mem⟩ := put 0 mem
    rw [sep_comm_l, sep_assoc] at mem
    obtain ⟨f, mem⟩ := put 0 mem
    rw [sep_comm_l, sep_assoc] at mem
    obtain ⟨g, mem⟩ := put 0 mem
    rw [sep_comm_l] at mem
    obtain ⟨h, mem⟩ := put 0 mem
    have result : (blocks (p+64) xs ⋆ (rowAt p blank ⋆ R))
        (write (write (write (write (write (write (write (write m p 0)
          (p+8) 1) (p+16) 0) (p+24) 0) (p+32) 0) (p+40) 0) (p+48) 0) (p+56) 0) := by
      refine Eq.mp (congrFun ?_ _) mem
      simp only [rowAt, blank]; ac_rfl
    obtain ⟨out, trace, post⟩ := ih (p+64) _ _ result
    refine ⟨out, .more (x := x) a b c d e f g h trace, ?_⟩
    rw [List.length_cons, List.replicate_succ, blocks, sep_assoc, sep_comm_l]
    exact post

end RaftInitialize
