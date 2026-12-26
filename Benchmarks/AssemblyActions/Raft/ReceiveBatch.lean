module

public import Receive
public import Packets
import all Kraken.Separation

/-! A descriptor holds three pointers, to the raw message, the recipient
view and the log. Descriptors may share all read-only data. The destination
has one pair of words per descriptor, in the same order. -/

@[expose] public section

namespace RaftReceive
open GenericLace.Native Std.ExtHashMap RaftPackets

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Inputs (m : Mem 64) (src : W) : List Data → Prop
  | [] => True
  | d :: ds => ∃ p q log, Cell src p m ∧ Cell (src+8) q m ∧ Cell (src+16) log m ∧
      Read m p q log d ∧ Inputs m (src+24) ds

def output (d : Data) := words (Policy.run d)

def storage (source : Mem 64) (dst : W) (spare : List Entry) : Mem 64 → Prop :=
  (fun m => m = source) ⋆ slots dst spare

inductive Steps : W → W → List Data → Mem 64 → Mem 64 → Prop
  | done {src dst m} : Steps src dst [] m m
  | more {src dst m out d ds p q log oldCode oldValue}
      (message : Cell src p m) (row : Cell (src+8) q m) (entries : Cell (src+16) log m)
      (read : Read m p q log d) (fit : Fits d)
      (k : Cell dst oldCode m) (v : Cell (dst+8) oldValue (write m dst (output d).1))
      (tail : Steps (src+24) (dst+16) ds (put m dst (output d)) out) :
      Steps src dst (d::ds) m out

private theorem liftCell {source m : Mem 64} {R : Mem 64 → Prop}
    (mem : ((fun t => t = source) ⋆ R) m) (p x : W) (h : Cell p x source) : Cell p x m := by
  obtain ⟨F, cell⟩ := h
  have full : ((wordAt p x ⋆ F) ⋆ R) m :=
    sep_mono (fun _ eq => eq.symm ▸ cell) (fun _ => id) mem
  rw [sep_assoc] at full
  exact ⟨_, full⟩

private theorem liftRead {source m : Mem 64} {p q log : W} {d : Data}
    (inc : ∀ a x, Cell a x source → Cell a x m) (h : Read source p q log d) :
    Read m p q log d :=
  ⟨inc _ _ h.count, inc _ _ h.kind, inc _ _ h.sent, inc _ _ h.sender, inc _ _ h.last,
   inc _ _ h.index, inc _ _ h.grant, inc _ _ h.prev, inc _ _ h.prior, inc _ _ h.entries,
   inc _ _ h.first, inc _ _ h.committed, inc _ _ h.success, inc _ _ h.matched,
   inc _ _ h.current, inc _ _ h.role, inc _ _ h.size, inc _ _ h.tail, inc _ _ h.voted,
   inc _ _ h.known, inc _ _ h.commit, inc _ _ h.next, fun nz ok => inc _ _ (h.before nz ok),
   fun ok => inc _ _ (h.after ok)⟩

theorem batch (source : Mem 64) (src dst : W) (xs : List Data) (spare : List Entry)
    (room : spare.length = xs.length) (inputs : Inputs source src xs)
    (fit : ∀ d ∈ xs, Fits d) (R : Mem 64 → Prop) (m : Mem 64)
    (mem : (storage source dst spare ⋆ R) m) :
    ∃ out, Steps src dst xs m out ∧ (storage source dst (xs.map output) ⋆ R) out := by
  induction xs generalizing src dst spare R m with
  | nil => cases spare <;> first | exact ⟨m, .done, mem⟩ | simp at room
  | cons d ds ih =>
    cases spare with
    | nil => simp at room
    | cons x spare =>
      simp only [List.length_cons, Nat.succ.injEq] at room
      obtain ⟨p,q,log,msg,row,entries,read,tail⟩ := inputs
      rw [storage, sep_assoc] at mem
      have inc := liftCell mem
      rw [sep_comm_l, slots, sep_assoc] at mem
      have k : Cell dst x.1 m := ⟨_, mem⟩
      have m1 := Mem.storeInt_sep _ 8 _ _ _ ⟨mem, Int.toBytes_length _ _⟩ (output d).1.toInt
      rw [sep_comm_l, sep_assoc] at m1
      have v : Cell (dst+8) x.2 (write m dst (output d).1) := ⟨_, m1⟩
      have m2 := Mem.storeInt_sep _ 8 _ _ _ ⟨m1, Int.toBytes_length _ _⟩ (output d).2.toInt
      let F := wordAt dst (output d).1 ⋆ (wordAt (dst+8) (output d).2 ⋆ R)
      have next : (storage source (dst+16) spare ⋆ F) (put m dst (output d)) := by
        refine Eq.mp (congrFun ?_ _) m2
        simp only [F, storage, wordAt]
        ac_rfl
      obtain ⟨out, trace, post⟩ := ih (src+24) (dst+16) spare room tail
        (fun _ h => fit _ (List.mem_cons_of_mem _ h)) F _ next
      refine ⟨out, .more (inc _ _ msg) (inc _ _ row) (inc _ _ entries)
        (liftRead inc read) (fit _ List.mem_cons_self) k v trace, ?_⟩
      refine Eq.mp (congrFun ?_ _) post
      simp only [F, storage, slots, List.map_cons]
      ac_rfl

end RaftReceive
