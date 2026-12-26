module

public import Witness
public import RecordedInv
import all Lasso.InternNat.Check
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Boundary.Witness
open GenericLace.Native Lasso Lasso.InternNat Std.ExtHashMap Stack Flush

variable {σ : Type u}

/-- The single link at offset 48 in each open ancestor frame. These
are in the untouched memory of a closing root. -/
def links (l : Layout σ) : W → List (Frame σ Nat) → Mem 64 → Prop
  | _, [] => emp
  | frame, f :: fs => wordAt (frame+48) (endAt l.live f.val.pos 24) ⋆
      links l (frame-80) fs

/-- Start at the current frame and walk backwards by 80 bytes. Each
link leads to a live slot whose first word is the vertex identity. -/
def walk (m : Mem 64) (ptr : σ → W) : W → List σ → Prop
  | _, [] => True
  | frame, q :: qs => ∃ slot, Cell (frame+48) slot m ∧ Cell slot (ptr q) m ∧
      walk m ptr (frame-80) qs

private theorem slot_at (l : Layout σ) (qs : List σ) (ss : List (Array σ)) (os : List (Array Nat))
    (size : ss.length = qs.length) (opts : os.length = qs.length)
    {p : W} {R : Mem 64 → Prop} {m : Mem 64}
    (mem : (liveAt l p (qs.zip (ss.zip os)) ⋆ R) m) (i : Nat) (h : i < qs.length) :
    Cell (endAt p i 24) (l.ptr qs[i]) m := by
  induction qs generalizing ss os p R i with
  | nil => contradiction
  | cons q qs ih =>
    cases ss with
    | nil => simp at size
    | cons s ss =>
      cases os with
      | nil => simp at opts
      | cons o os =>
        rw [List.zip_cons_cons, List.zip_cons_cons, liveAt, sep_assoc] at mem
        cases i with
        | zero => simpa [endAt] using rowAt.read mem
        | succ k =>
          rw [endAt_succ, List.getElem_cons_succ]
          rw [sep_comm_l] at mem
          exact ih ss os (Nat.succ.inj size) (Nat.succ.inj opts) mem k (Nat.lt_of_succ_lt_succ h)

private theorem follow (l : Layout σ) (fs : List (Frame σ Nat))
    {m : Mem 64} {p : W} {R : Mem 64 → Prop} (mem : (links l p fs ⋆ R) m)
    (live : ∀ f ∈ fs, Cell (endAt l.live f.val.pos 24) (l.ptr f.val.state) m) :
    walk m l.ptr p (fs.map (·.val.state)) := by
  induction fs generalizing p R with
  | nil => trivial
  | cons f fs ih =>
    rw [links,sep_assoc] at mem
    refine ⟨_,⟨_,mem⟩,live f List.mem_cons_self,?_⟩
    rw [sep_comm_l] at mem
    exact ih mem fun g hg => live g (List.mem_cons_of_mem _ hg)

variable [BEq σ] [Hashable σ] [Inhabited σ] {L : Type w} {c : Component σ}

/-- The path obtained by following the frame pointers, reversed for
reporting, is exactly the stem returned by the interned driver. -/
theorem stem (cs : CompiledSpec σ L) (cr : Nat) (b : Cut c) (v : c.Valid cs.numMarks)
    (spec mask : W) (rest : List (Frame σ Nat))
    {succs : σ → Array σ} {expand : σ → Array σ × Array (Std.HashSet Nat) × Array Nat}
    (inv : InvF succs expand (c.step :: rest.map (·.val)) c.a)
    {R F : Mem 64 → Prop} {m : Mem 64}
    (mem : (c.found (c.fields cs.numMarks
      (b.data cs cr spec mask (links c.l (c.frame-80) rest ⋆ R))) ⋆ F) m) :
    walk m c.l.ptr c.frame (c.step.state :: rest.map (·.val.state)) := by
  have lookup : ∀ f ∈ c.step :: rest.map (·.val),
      Cell (endAt c.l.live f.pos 24) (c.l.ptr f.state) m := by
    have hs : c.retained.liveSuccs.size = c.retained.live.size := v.valid.succs
    have ho : c.retained.liveOpts.size = c.retained.live.size := v.valid.opts
    have limit : c.step.pos ≤ c.retained.live.size := Nat.le_of_lt v.pos
    rw [Component.found, sep_assoc, liveAfter, ← separate c.l c.keys limit hs ho,
        region, sep_assoc, sep_comm_l] at mem
    intro f member
    obtain ⟨bound, state, _⟩ := inv.frames f member
    have pos : f.pos < c.retained.live.toList.length := by simpa [Component.retained] using bound
    rw [← state, getElem!_pos c.a.live f.pos bound]
    exact slot_at c.l c.retained.live.toList c.retained.liveSuccs.toList c.retained.liveOpts.toList
      (by simpa using hs) (by simpa using ho) mem _ pos
  refine ⟨_,?_,lookup c.step List.mem_cons_self,?_⟩
  · rw [Component.found, sep_assoc, sep_comm_l, sep_assoc] at mem
    exact (limits.read mem).2
  · have all : ∀ f ∈ rest, Cell (endAt c.l.live f.val.pos 24) (c.l.ptr f.val.state) m :=
      fun f hf => lookup _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
    simp only [Component.found, Component.fields, Cut.data, sep_assoc] at mem
    repeat rw [sep_comm_l _ (links _ _ _)] at mem
    exact follow c.l rest mem all

end GenericLasso.Interned.Boundary.Witness
