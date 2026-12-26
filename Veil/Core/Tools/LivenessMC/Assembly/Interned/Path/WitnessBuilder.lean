module

public import WitnessResult
public import WitnessReuse
public import WitnessEmit
import all Lasso.SCC.WitnessExtraction
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u} [BEq σ] [Hashable σ]

def Request.phase : Request σ → W
  | .first => 1
  | .seek .. => 2
  | .link .. => 3
  | .close .. => 4

def Request.count : Request σ → Nat
  | .first => 3
  | r => cost r

def Request.starts (g : Graph σ) : Request σ → List σ
  | .first => g.scc.toList
  | r => [source g r]

def Request.edges (g : Graph σ) : Request σ → σ → Array σ
  | .first => fun _ => #[]
  | _ => g.succs

def Request.target (g : Graph σ) : Request σ → σ → Bool
  | .first => g.hasRow
  | .seek _ need => fun v => (g.pick need v).isSome
  | .link a _ => (· == a)
  | .close _ => (· == g.anchor)

def Request.valid (g : Graph σ) : Request σ → Prop
  | .first => g.anchor ∈ g.scc
  | .seek cur need => cur ∈ g.scc ∧ Fits need
  | .link a b => g.anchor ∈ g.scc ∧ a ∈ g.scc ∧ b ∈ g.scc
  | .close cur => cur ∈ g.scc ∧ g.anchor ∈ g.scc

def Request.ready (g : Graph σ) (ptr : σ → W) (x : Control) (r : Request σ) :=
  x.src = ptr (source g r) ∧
  match r with
  | .first => x.low = lo ∅ ∧ x.high = hi ∅
  | .seek _ need => x.low = lo need ∧ x.high = hi need
  | .link a b => x.first = ptr a ∧ x.second = ptr b ∧ ∃ marks, x.low = lo marks ∧ x.high = hi marks
  | .close _ => ∃ marks, x.low = lo marks ∧ x.high = hi marks

structure Network (σ : Type u) [BEq σ] [Hashable σ] where
  g : Graph σ
  ptr : σ → W
  inside : g.anchor ∈ g.scc
  filtered : ∀ a ∈ g.scc, ∀ b ∈ g.succs a, g.scc.contains b
  degree : ∀ a ∈ g.scc, (g.succs a).toList.length < 2 ^ 64
  unique : ∀ a ∈ g.scc, ∀ b ∈ g.scc, ptr a = ptr b ↔ a = b
  nonzero : ∀ a ∈ g.scc, ptr a ≠ 0
  p : W
  cursor : p+144 ≠ 0
  roots : W
  queue : W
  gen : W
  base : W

namespace Network
variable [LawfulBEq σ] [LawfulHashable σ] (d : Network σ)

def keys := d.g.scc.toList

omit [LawfulHashable σ] in
theorem mem (v : σ) : v ∈ d.keys ↔ v ∈ d.g.scc := by simp [keys]

omit [LawfulHashable σ] in
theorem closed (v : σ) (inside : v ∈ d.keys) : (d.g.succs v).toList ⊆ d.keys := by
  intro b hit
  exact (d.mem b).mpr (Std.HashSet.mem_iff_contains.mpr
    (d.filtered v ((d.mem v).mp inside) b (by simpa using hit)))

def search (req : Request σ) (stamp : W) : Query σ where
  ptr := d.ptr
  keys := d.keys
  nd := (Std.HashSet.distinct_toList (m := d.g.scc)).imp (fun h => by simpa using h)
  gen := d.gen
  stamp := stamp
  tag := fun _ => d.gen
  domain := d.g.scc
  test := fun v h => iff_of_true rfl (Std.HashSet.mem_iff_contains.mp ((d.mem v).mp h))
  succs := req.edges d.g
  covered := by
    intro v h
    cases req with
    | first => simp [Request.edges]
    | _ => exact d.closed _ h
  short := by
    intro v h
    cases req with
    | first => simp [Request.edges]
    | _ => exact d.degree _ ((d.mem v).mp h)
  target := req.target d.g

omit [LawfulHashable σ] in
theorem starts {req : Request σ} (valid : req.valid d.g) :
    req.starts d.g ⊆ d.keys ∧ (req.starts d.g).length ≤ d.keys.length := by
  cases req with
  | first => exact ⟨List.Subset.refl _,Nat.le_refl _⟩
  | _ =>
    have inside := (d.mem _).mpr valid.1
    exact ⟨by intro v h; obtain rfl := List.mem_singleton.mp h; exact inside,List.length_pos_of_mem inside⟩

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem marks {req : Request σ} {x : Control} (ready : req.ready d.g d.ptr x) :
    ∃ ms, x.low = lo ms ∧ x.high = hi ms := by
  cases req with
  | first => exact ⟨_,ready.2⟩
  | seek => exact ⟨_,ready.2⟩
  | link => exact ready.2.2.2
  | close => exact ready.2

omit [LawfulBEq σ] [LawfulHashable σ] in
def rootsAt := row d.ptr (fun _ => ∅) d.roots d.keys

omit [LawfulBEq σ] [LawfulHashable σ] in
def seedAddr (req : Request σ) := if req.phase = 1 then d.roots else d.p+88

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem seed_len (req : Request σ) :
    (if req.phase = 1 then d.keys.length else 1) = (req.starts d.g).length := by
  cases req <;> simp [Request.phase,Request.starts,keys]

omit [LawfulBEq σ] [LawfulHashable σ] in
theorem seed_row {req : Request σ} {x : Control} (ready : req.ready d.g d.ptr x) :
    ∃ mark extra, x.atMem (d.p+88) ⋆ d.rootsAt =
      row d.ptr mark (d.seedAddr req) (req.starts d.g) ⋆ extra := by
  by_cases first : req.phase = 1
  · have eq : req = .first := by cases req <;> simp [Request.phase] at first ⊢
    subst req
    exact ⟨fun _ => ∅,x.atMem (d.p+88),sep_comm ..⟩
  obtain ⟨ms,low,high⟩ := d.marks ready
  have starts : req.starts d.g = [source d.g req] := by
    cases req <;> first | rfl | contradiction
  let c := d.p+88
  refine ⟨fun _ => ms,wordAt (c+24) x.top ⋆ (wordAt (c+32) x.first ⋆
    (wordAt (c+40) x.second ⋆ (wordAt (c+48) x.base ⋆ d.rootsAt))),?_⟩
  simp only [Control.atMem,c,seedAddr,ite_eq_right first,starts,row,sep_emp,ready.1,low,high,sep_assoc]

end Network

end GenericLasso.Interned.Path.Stitch
