module

public import WitnessStitch
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Std.ExtHashMap

structure Control where
  src : W
  low : W
  high : W
  top : W
  first : W
  second : W
  base : W

inductive Phase | done | any | seek | link | back

def Phase.word : Phase → W
  | .done => 0
  | .any => 1
  | .seek => 2
  | .link => 3
  | .back => 4

structure Edge where
  addr : W
  dst : W
  low : W
  high : W

def Edge.atMem (e : Edge) : Region :=
  wordAt e.addr e.dst ⋆ (wordAt (e.addr+8) e.low ⋆ wordAt (e.addr+16) e.high)

inductive Reply
  | init
  | first (p q : W)
  | marked (top : W) (e : Edge) (nz : e.addr ≠ 0)
  | miss
  | link (top : W)
  | back (top : W)

def Reply.phase : Reply → Phase
  | .init => .done
  | .first .. => .any
  | .marked .. | .miss => .seek
  | .link .. => .link
  | .back .. => .back

def Reply.result : Reply → W
  | .init | .miss => 0
  | .first p _ | .marked p .. | .link p | .back p => p

def Reply.edge : Reply → W
  | .first _ q => q
  | .marked _ e _ => e.addr
  | _ => 0

def Reply.body : Reply → Region
  | .marked _ e _ => e.atMem
  | _ => emp

namespace Control

def atMem (x : Control) (c : W) : Region :=
  wordAt c x.src ⋆ (wordAt (c+8) x.low ⋆ (wordAt (c+16) x.high ⋆
    (wordAt (c+24) x.top ⋆ (wordAt (c+32) x.first ⋆
    (wordAt (c+40) x.second ⋆ wordAt (c+48) x.base)))))

theorem predecessor (p : W) :
    BitVec.ofNat 64 ((18446744073709551608 + p.toNat) % 18446744073709551616) = p-8#64 := by
  change BitVec.ofNat 64 (((-8#64).toNat + p.toNat) % 2 ^ 64) = p-8#64
  rw [← BitVec.toNat_add,BitVec.ofNat_toNat,BitVec.add_comm,← BitVec.sub_eq_add_neg]
  simp

def discard (x : Control) (top : W) : Control := {x with top := top - 8}

def take (x : Control) (top : W) (e : Edge) : Control :=
  {x with src := e.dst,top,low := clearWord x.low e.low,high := clearWord x.high e.high}

def step (x : Control) : Reply → Control × Phase
  | .init => (x,if x.low ||| x.high = 0 then .any else .seek)
  | .first p q => if p = 0 then (x,.done) else ({x with first := p,second := q},.link)
  | .marked top e _ =>
    let y := x.take top e
    (y,if y.low ||| y.high = 0 then .back else .seek)
  | .miss => if x.top = x.base then (x,.done) else (x.discard x.top,.done)
  | .link top => ({x with src := x.second,top},.back)
  | .back top => (x.discard top,.done)

variable {x : Control} {c : W} {R : Region} {m : Mem 64}

theorem read (h : (x.atMem c ⋆ R) m) :
    Cell c x.src m ∧ Cell (c+8) x.low m ∧ Cell (c+16) x.high m ∧
    Cell (c+24) x.top m ∧ Cell (c+32) x.first m ∧ Cell (c+40) x.second m ∧
    Cell (c+48) x.base m := by
  simp only [atMem,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+8) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+16) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+24) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+32) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+40) _)] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (c+48) _)] at h
  exact ⟨_,h⟩

private theorem update {a b : W} (v : W) (h : (wordAt a b ⋆ R) m) :
    (wordAt a v ⋆ R) (write m a v) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ _

theorem setSrc (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with src := v} : Control).atMem c ⋆ R) (write m c v) := by
  simp only [atMem,sep_assoc] at h ⊢
  exact update v h

theorem setLow (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with low := v} : Control).atMem c ⋆ R) (write m (c+8) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+8) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+8) _)]
  exact update v h

theorem setHigh (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with high := v} : Control).atMem c ⋆ R) (write m (c+16) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+16) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+16) _)]
  exact update v h

theorem setTop (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with top := v} : Control).atMem c ⋆ R) (write m (c+24) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+24) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+24) _)]
  exact update v h

theorem setFirst (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with first := v} : Control).atMem c ⋆ R) (write m (c+32) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+32) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+32) _)]
  exact update v h

theorem setSecond (v : W) (h : (x.atMem c ⋆ R) m) :
    (({x with second := v} : Control).atMem c ⋆ R) (write m (c+40) v) := by
  simp only [atMem,sep_assoc] at h ⊢
  repeat rw [sep_comm_l _ (wordAt (c+40) _)] at h
  repeat rw [sep_comm_l _ (wordAt (c+40) _)]
  exact update v h

end Control

theorem Edge.read {e : Edge} {R : Region} {m : Mem 64} (h : (e.atMem ⋆ R) m) :
    Cell e.addr e.dst m ∧ Cell (e.addr+8) e.low m ∧ Cell (e.addr+16) e.high m := by
  simp only [atMem,sep_assoc] at h
  refine ⟨⟨_,h⟩,?_⟩
  rw [sep_comm_l] at h
  refine ⟨⟨_,h⟩,?_⟩
  repeat rw [sep_comm_l _ (wordAt (e.addr+16) _)] at h
  exact ⟨_,h⟩

end GenericLasso.Interned.Path.Stitch
