module

public import WitnessRoute
public import WitnessDriver
import all Lasso.SCC.WitnessExtraction
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Path.Stitch
open GenericLace.Native Lasso Stack Std.ExtHashMap

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] [LawfulBEq σ] [LawfulHashable σ]

namespace Network

variable (d : Network σ)

private theorem connector_inside (a b : σ) (inside : a ∈ d.g.scc) :
    ∀ v ∈ connector d.g.scc d.g.succs a b, v ∈ d.g.scc := by
  intro v hv
  unfold connector at hv
  cases eq : bfsFindPath d.g.scc d.g.succs [a] (· == b) with
  | none =>
    simp [eq] at hv
    exact hv.symm ▸ inside
  | some path =>
    simp only [eq,Option.getD_some] at hv
    obtain ⟨_,_,_,mem,_⟩ := bfsFindPath_sound _ _ _ _ _ eq
    exact Std.HashSet.mem_iff_contains.mpr (mem v hv)

theorem insidePath {req : Request σ} {path : List σ} (route : d.g.Route req path)
    (legal : req.valid d.g) : ∀ v ∈ path, v ∈ d.g.scc := by
  induction route with
  | absent | fail => simp
  | @first v y path edge _ ih =>
    obtain ⟨hv,hy,_⟩ := findAnyEdge_sound _ _ _ _ edge
    exact ih ⟨d.inside,Std.HashSet.mem_iff_contains.mpr hv,Std.HashSet.mem_iff_contains.mpr hy⟩
  | @link a b path _ ih =>
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · exact d.connector_inside _ _ d.inside _ left
    exact ih ⟨legal.2.2,d.inside⟩ _ right
  | @close v => exact d.connector_inside _ _ legal.1
  | @edge cur need part a b path fit hit last choice more ih =>
    intro v hv
    rcases List.mem_append.mp hv with left | right
    · obtain ⟨_,_,_,mem,_⟩ := bfsFindPath_sound _ _ _ _ _ hit
      exact Std.HashSet.mem_iff_contains.mpr (mem _ left)
    obtain ⟨_,inside,_⟩ := pickMarkedNext_sound _ _ _ _ _ _ choice
    refine ih ?_ v right
    rw [Graph.next]
    split
    · exact ⟨Std.HashSet.mem_iff_contains.mpr inside,d.inside⟩
    · exact ⟨Std.HashSet.mem_iff_contains.mpr inside,fit.remove _⟩

theorem loopFacts (n : Nat) (fit : n ≤ 128) (room : (n+2)*(d.keys.length+1) < 2 ^ 60) :
    let loop := stitchCycleAt d.g.scc d.g.succs d.g.labels n d.g.anchor
    loop.length < 2^60 ∧ ∀ v ∈ loop, v ∈ d.g.scc := by
  intro loop
  obtain ⟨path,route,eq⟩ := d.g.route n fit
  obtain ⟨valid,_,costBound,_⟩ := d.initial n fit
  have inside : legal d.keys d.g (d.g.beginAt n) := by
    rw [Graph.beginAt]
    split <;> exact (d.mem _).mpr d.inside
  have nd : d.keys.Nodup := (d.search .first 0).nd
  have cap := Nat.lt_of_le_of_lt (Graph.Route.bound d.keys nd route inside
    (fun v => (d.mem v).mpr) d.closed)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (d.keys.length+1) costBound) room)
  unfold loop
  rw [←eq,List.length_dropLast]
  refine ⟨by omega,?_⟩
  intro v hv
  refine d.insidePath route valid v ?_
  by_cases nil : path = []
  · simp [nil] at hv
  rw [←List.dropLast_concat_getLast nil]
  exact List.mem_append_left _ hv

end Network
end GenericLasso.Interned.Path.Stitch

namespace GenericLasso.Interned.Path.Validate
open GenericLace.Native Lasso Stitch Stack Std.ExtHashMap

variable {σ : Type u} {L : Type w} [BEq σ] [Hashable σ] [LawfulBEq σ]

/-- Fixed report inputs that can be installed before the cycle is built.
The builder and the validator share a pointer assignment and loop base. -/
structure Descriptor (σ : Type u) (L : Type w) where
  s : Snapshot σ L
  stem : List σ
  roots : W
  src : W
  spec : W
  addr : W

namespace Descriptor
variable (j : Descriptor σ L) (d : Network σ)

def job (loop : List σ) : Job σ L :=
  ⟨j.s,d.ptr,j.stem,loop,j.roots,j.src,d.base,j.spec⟩

structure Valid : Prop where
  spec : FitsSpec j.s
  initial : ∀ a ∈ j.s.starts, ∀ b ∈ j.stem, d.ptr a = d.ptr b ↔ a = b
  overlap : ∀ a ∈ j.stem, ∀ b ∈ d.g.scc, d.ptr a = d.ptr b ↔ a = b
  roots : j.s.starts.length < 2 ^ 64
  stem : j.stem.length < 2 ^ 60

omit [LawfulBEq σ] in
theorem validLoop (valid : j.Valid d) {loop : List σ}
    (small : loop.length < 2^60) (inside : ∀ v ∈ loop, v ∈ d.g.scc) :
    (j.job d loop).Valid :=
  ⟨valid.spec,valid.roots,valid.stem,small,valid.initial,
    fun a ha b hb => valid.overlap a ha b (inside b hb),
    fun v hv => d.nonzero v (inside v hv)⟩

def reserved (phase mode base top : W) (x : Walker) (a : Answer) :=
  let p := j.addr
  let r := j.job d []
  Boundary.header p phase mode ⋆ (wordAt (p+48) base ⋆ (wordAt (p+56) top ⋆
    (wordAt (p+8) j.roots ⋆ (wordAt (p+16) (.ofNat 64 j.s.starts.length) ⋆
     (wordAt (p+24) j.src ⋆ (wordAt (p+40) r.stemEnd ⋆ (x.atMem (p+104) ⋆
     (r.masks p ⋆ (r.specAt ⋆ (Job.reply p a ⋆ (wordsAt j.roots (j.s.starts.map d.ptr) ⋆
       wordsAt j.src (j.stem.map d.ptr))))))))))))

def prepare (base endp : W) (m : Mem 64) :=
  let t := write (write m (j.addr+32) 0) j.addr 0
  write (write t (j.addr+48) base) (j.addr+56) endp

omit [LawfulBEq σ] in
theorem transfer {phase mode base top : W} {x : Walker} {a : Answer}
    {loop : List σ} {R : Region} {m : Mem 64}
    (mem : (j.reserved d phase mode base top x a ⋆ (wordsAt d.base (loop.map d.ptr) ⋆ R)) m) :
    let r := j.job d loop
    (Boundary.header j.addr 0 0 ⋆ r.body j.addr x a R) (j.prepare d.base r.loopEnd m) := by
  intro r
  let p := j.addr
  let payload := wordAt (p+8) j.roots ⋆ (wordAt (p+16) (.ofNat 64 j.s.starts.length) ⋆
    (wordAt (p+24) j.src ⋆ (wordAt (p+40) r.stemEnd ⋆ (x.atMem (p+104) ⋆
      (r.masks p ⋆ (r.specAt ⋆ (Job.reply p a ⋆ (r.arrays ⋆ R))))))))
  have initial : (Boundary.header p phase mode ⋆ (wordAt (p+48) base ⋆
      (wordAt (p+56) top ⋆ payload))) m := by
    refine Eq.mp ?_ mem
    unfold reserved payload Job.arrays vectors
    dsimp only [p,r,job,Job.stemEnd,Job.specAt,Job.masks]
    apply congrArg (fun r : Region => r m)
    ac_rfl
  have h := (Boundary.write_header 0 0 initial).2.2
  rw [sep_comm_l] at h
  have i := Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ d.base.toInt
  repeat rw [sep_comm_l _ (wordAt (p+56) _)] at i
  have u := Mem.storeInt_sep _ 8 _ _ _ ⟨i,Int.toBytes_length _ _⟩ r.loopEnd.toInt
  change (wordAt (p+56) r.loopEnd ⋆ (wordAt (p+48) d.base ⋆ (Boundary.header p 0 0 ⋆ payload)))
    (j.prepare d.base r.loopEnd m) at u
  refine Eq.mp ?_ u
  change _ = (Boundary.header p 0 0 ⋆ r.body p x a R) _
  unfold payload Job.body Job.inputs Job.paths
  apply congrArg (fun r : Region => r (j.prepare d.base (j.job d loop).loopEnd m))
  dsimp only [p,r,job]
  ac_rfl

end Descriptor
end GenericLasso.Interned.Path.Validate
