module

public import PassSelection
public import PassRoots
import all Kraken.Separation

/-! A model callback may update its own storage. Separate it from the
DFS arena for expansion and for capture of a pending component. -/
@[expose] public section

namespace GenericLasso.Interned.Loop.Arena
open GenericLace.Native Lasso Lasso.InternNat Boundary Slices Stack Flush Scan Std.ExtHashMap

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] (c : Arena σ L)
    {a : StreettAuxF σ} {f : Frame σ Nat} {fs : Frames σ}
    {mask : Nat} {bits : List W}

theorem separate_model (b : StreettAuxF σ) (fs : Frames σ) (bits : List W)
    (old : W) (q : σ) (ms : Std.HashSet Nat) (S R F : Region) :
    c.preserved b fs bits old (S ⋆ (R ⋆ F)) q ms =
      c.preserved b fs bits old (S ⋆ R) q ms ⋆ F := by
  simp only [preserved,waiting]
  ac_rfl

theorem separate_root (b : StreettAuxF σ) (bits : List W)
    (old : W) (q : σ) (S P R F : Region) :
    c.preserved b [] bits old (S ⋆ (P ⋆ (R ⋆ F))) q ∅ =
      c.preserved b [] bits old (S ⋆ (P ⋆ R)) q ∅ ⋆ F := by
  rw [←sep_assoc P,c.separate_model]

def selection (x : Component σ) (mask : W) (T : Region) :=
  x.fields c.cs.numMarks (x.property c.cs c.committed c.spec mask ⋆ T)

variable [Inhabited σ]

def atSelection (h : Invariant c.d c.cs a (f::fs) bits) (mask : Nat)
    (selected : W) (kept R : Region) :=
  let b := Recorded.materialize a (f::fs)
  (c.closing a f fs bits mask).fields c.cs.numMarks
    ((c.split h mask).data c.cs c.committed c.spec selected (c.retainedFrame b f fs bits kept R))

theorem separate_pending (h : Invariant c.d c.cs a (f::fs) bits)
    (mask : Nat) (selected : W) (kept S R : Region) :
    let x := c.closing a f fs bits mask
    ∃ tail, ∀ F, x.pending.before (c.atSelection h mask selected kept (S ⋆ (R ⋆ F))) =
      x.pending.before (c.selection x selected tail) ⋆ F := by
  intro x
  let b := Recorded.materialize a (f::fs)
  let T := c.retainedFrame b f fs bits kept (S ⋆ R)
  refine ⟨wordAt (c.pass+120) (.ofNat 64 c.cs.numOptions) ⋆
      (wordAt (c.pass+144) (.ofNat 64 ((1 <<< c.cs.numOptions) - 1)) ⋆ (c.buffers b bits ⋆ T)),?_⟩
  intro F
  simp only [atSelection,selection,Component.fields,Cut.data,retainedFrame,extra,Pending.before,T,
    buffers,x,split,closing,l,b]
  ac_rfl

theorem separate_found (h : Invariant c.d c.cs a (f::fs) bits)
    (mask : Nat) (selected : W) (kept S R : Region) :
    let x := c.closing a f fs bits mask
    ∃ tail, ∀ F, x.found (c.atSelection h mask selected kept (S ⋆ (R ⋆ F))) =
      wordAt (c.pass+152) (.ofNat 64 (c.prior + (a.live.size+a.dead.size))) ⋆ (F ⋆ tail) := by
  intro x
  have size : (Recorded.materialize a (f::fs)).live.size = a.live.size :=
    congrArg Array.size (Recorded.preserved a _).1
  have count : (Recorded.materialize a (f::fs)).dead = a.dead := (Recorded.preserved a _).2.2.1
  refine' ⟨_, ?_⟩
  swap
  intro F
  simp only [Component.found,atSelection,Component.fields,Cut.data,retainedFrame,extra,size,count]
  repeat rw [sep_comm_l _ (wordAt (c.pass+152) _)]
  rw [sep_comm _ F]
  repeat rw [sep_comm_l _ F]

theorem countFits (h : Invariant c.d c.cs a fs bits) :
    c.prior + (a.live.size + a.dead.size) < 2 ^ 64 := by
  have := h.history.budget
  have := c.counter
  omega

end GenericLasso.Interned.Loop.Arena
