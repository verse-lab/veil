module

public import Invariant
public import Slices
import all Dispatch
import all Lasso.SCC.DijkstraSCC
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Cross
open Lasso GenericLace.Native Stack Loop Std.ExtHashMap Dispatch

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Only fields that the Dijkstra dispatch site actually reads. The
exhausted-row case requires neither a target nor an incoming mark. -/
def metadata (i : Input) (frame marks bits : W) :=
  wordAt (frame+32) i.edges ⋆ (wordAt (frame+40) marks ⋆
    (if i.idx = i.size then emp else wordAt (marks + (i.idx <<< 3)) bits))

def window (i : Input) (frame marks bits idx : W) :=
  i.memory idx ⋆ metadata i frame marks bits

theorem routing {i : Input} {frame marks bits : W} {R : Region} {m : Mem 64}
    (cursor : i.cursor = frame+16) (mode : i.action = 0 ∨ i.action = 2)
    (mem : (window i frame marks bits i.next ⋆ R) m) :
    Cell (frame + 16) (i.idx + 1) m ∧ Cell (frame + 40) marks m ∧
    Cell (marks + (i.idx <<< 3)) bits m ∧ Cell (frame + 32) i.edges m ∧
    Cell (i.edges + (i.idx <<< 4)) i.ptr m := by
  have ne : i.idx ≠ i.size := by
    intro eq
    rw [Input.action, ite_eq_left eq] at mode
    split at mode <;> try split at mode
    all_goals revert mode; decide
  simp only [window,metadata,Input.memory,Input.next,ne,ite_false,cursor,sep_assoc] at mem
  refine ⟨⟨_,mem⟩,?_,?_,?_,?_⟩
  · repeat rw [sep_comm_l _ (wordAt _ marks)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt _ bits)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt _ i.edges)] at mem
    exact ⟨_,mem⟩
  · repeat rw [sep_comm_l _ (wordAt _ i.ptr)] at mem
    exact ⟨_,mem⟩

namespace Search

variable {σ : Type u} (c : Search σ)

def input (f : Step σ) (fs : List (Step σ)) (ptr raw : W) : Input :=
  ⟨c.frame fs.length+16,c.edge (used fs),ptr,.ofNat 64 f.idx,.ofNat 64 f.succ.size,raw,0,0,0,0⟩

variable [BEq σ] [Hashable σ] [Inhabited σ] {a : DijkstraAux σ} {c : Search σ}
    {f : Step σ} {fs : List (Step σ)} (n : Nat) (R : Region)

theorem at_end (h : Invariant c a (f::fs)) (endRow : ¬ f.idx < f.succ.size) :
    let i := c.input f fs 0 0
    i.action = 4 ∧ i.next = i.idx ∧
    ∃ T, c.loop n a (f::fs) R =
      window i (c.frame fs.length) (c.label (used fs)) 0 i.idx ⋆ T := by
  have eq := Nat.le_antisymm (h.rows f List.mem_cons_self).cursor (Nat.le_of_not_gt endRow)
  have plus : c.frame fs.length + 16 + 8 = c.frame fs.length + 24 := by
    rw [BitVec.add_assoc]; rfl
  simp only [input,Input.action,Input.next,eq,ite_true,ne_eq,not_true_eq_false,ite_false,
    true_and,loop,stack,fields,SpareFrame.atMem,window,metadata,Input.memory,plus,
    sep_emp,sep_assoc]
  repeat rw [sep_comm_l _ (wordAt (_ + 40) _)]
  repeat rw [sep_comm_l _ (wordAt (_ + 32) _)]
  repeat rw [sep_comm_l _ (wordAt (_ + 24) _)]
  repeat rw [sep_comm_l _ (wordAt (_ + 16) _)]
  exact ⟨_,rfl⟩

theorem at_edge (h : Invariant c a (f::fs)) (more : f.idx < f.succ.size) :
    let q := f.succ[f.idx]
    let bits := BitVec.ofNat 64 (marksToBitmask f.succMarks[f.idx]!)
    let i := c.input f fs (c.ptr q) (Stack.status a.liveIndex a.dead q)
    i.idx ≠ i.size ∧ ∃ T,
      c.loop n a (f::fs) R = window i (c.frame fs.length) (c.label (used fs)) bits i.idx ⋆ T ∧
      c.loop n a (advance f::fs) R =
        window i (c.frame fs.length) (c.label (used fs)) bits i.next ⋆ T := by
  have ok := h.rows f List.mem_cons_self
  have fit : f.succ.size < 2 ^ 64 := by
    have : c.d.degree ≤ (c.d.limit+1) * c.d.degree := Nat.le_mul_of_pos_left c.d.degree (Nat.succ_pos c.d.limit)
    have := c.d.edges
    have := ok.size
    omega
  have ne := mt (Dispatch.eq_word (Nat.lt_trans more fit) fit).mp (Nat.ne_of_lt more)
  obtain ⟨_,target,_⟩ := focus (g := Stack.status a.liveIndex a.dead)
    (f := Stack.status a.liveIndex a.dead) c.d.unique
    (ok.closed _ (Array.getElem_mem more)) c.ptr (fun _ _ => rfl)
  obtain ⟨_,edge⟩ := Boundary.Slices.edge c.ptr (c.edge (used fs)) f.succ #[] f.idx more
  obtain ⟨_,mark⟩ := Boundary.Slices.label (c.label (used fs))
    (f.succMarks.toList.map (fun x => BitVec.ofNat 64 (marksToBitmask x))) f.idx
    (by simpa [ok.labels] using more)
  rw [List.getElem_map,Array.getElem_toList,←getElem!_pos ..] at mark
  have plus : c.frame fs.length + 16 + 8 = c.frame fs.length + 24 := by
    rw [BitVec.add_assoc]; rfl
  refine ⟨ne,?_⟩
  simp only [loop,stack,fields,SpareFrame.atMem,row,component,states,advance,used,
    List.length_cons,input,window,metadata,Input.memory,Input.next,ne,ite_false,plus,
    target,edge,mark,sep_assoc]
  repeat rw [sep_comm_l _ (wordAt _ (.ofNat 64 (marksToBitmask _)))]
  repeat rw [sep_comm_l _ (wordAt (_ + 40) _)]
  repeat rw [sep_comm_l _ (wordAt (_ + 32) _)]
  repeat rw [sep_comm_l _ (wordAt (c.ptr _) _)]
  repeat rw [sep_comm_l _ (wordAt _ (c.ptr _))]
  repeat rw [sep_comm_l _ (wordAt (_ + 24) _)]
  repeat rw [sep_comm_l _ (wordAt (_ + 16) _)]
  refine ⟨_,rfl,?_⟩
  rw [BitVec.ofNat_add]
  rfl

end Search

def branchCode : DFSStatus → W
  | .unknown => 0
  | .dead => 1
  | .live => 2

variable {σ : Type u} [BEq σ] [Hashable σ] [Inhabited σ] [LawfulBEq σ] [LawfulHashable σ]

theorem classify {c : Search σ} {a : DijkstraAux σ} {fs : List (Step σ)}
    (inv : Invariant c a fs) (q : σ) (i : Input) (more : i.idx ≠ i.size)
    (raw : i.status = Stack.status a.liveIndex a.dead q) :
    i.action = branchCode (dijkstraGetStatus a q) ∧
    (dijkstraGetStatus a q = .live → i.raw = BitVec.ofNat 64 (a.liveIndex.getD q 0 + 1)) := by
  simp only [Input.action, Input.raw, more, ite_false, raw, Stack.status,
    dijkstraGetStatus,liveStatusOf,Std.HashMap.getD_eq_getD_getElem?]
  cases eq : a.liveIndex[q]? with
  | none =>
    have absent : ¬ a.liveIndex.contains q := by simpa using eq
    by_cases closed : a.dead.contains q = true <;>
      simp [absent,closed,branchCode]
  | some p =>
    have present : a.liveIndex.contains q = true := by
      by_contra absent
      have miss : a.liveIndex[q]? = none := Std.HashMap.getElem?_eq_none (by simpa using absent)
      rw [eq] at miss
      contradiction
    have cap : c.count * 80 < 2 ^ 64 := c.d.vertices
    have := (inv.wf.bwd q p eq).1
    have := inv.height
    obtain ⟨nz,nd⟩ := Dispatch.live_tag p (by omega)
    simp only [present,ite_true,branchCode,Option.getD_some,
      show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p+1) by rw [BitVec.ofNat_add];rfl,
      nz,nd,ite_false,true_implies,and_self]

end GenericLasso.Interned.Cross
