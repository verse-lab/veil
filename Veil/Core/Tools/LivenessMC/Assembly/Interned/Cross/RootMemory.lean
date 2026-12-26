module

public import RootStack
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Cross.RootStack
open GenericLace.Native Lasso Stack Loop Std.ExtHashMap

/-- The scan is read-only until it reaches its stopping root. -/
inductive Fold (base target : W) (m : Mem 64) : W → W → W → W → Prop where
  | last {p bits acc} (mask : Cell (p+8) acc m) (first : p = base) :
      Fold base target m p bits p (bits ||| acc)
  | keep {p bits acc root} (mask : Cell (p+8) acc m) (notFirst : p ≠ base)
      (pos : Cell p root m) (stop : (target - root).msb = false) :
      Fold base target m p bits p (bits ||| acc)
  | more {p bits acc root entry q k} (mask : Cell (p+8) acc m) (notFirst : p ≠ base)
      (pos : Cell p root m) (again : (target - root).msb = true)
      (incoming : Cell (p+16) entry m)
      (rest : Fold base target m (p-24) (bits ||| acc ||| entry) q k) :
      Fold base target m p bits q k

theorem slot_read {p : W} {r : RootEntry} {m : Mem 64} {R : Region}
    (mem : (slot p r ⋆ R) m) :
    Cell p (.ofNat 64 r.root) m ∧ Cell (p+8) (.ofNat 64 r.acc) m ∧ Cell (p+16) (.ofNat 64 r.entry) m := by
  simp only [slot,liveSlot,sep_assoc] at mem
  refine ⟨⟨_,mem⟩, ?_, ?_⟩
  · rw [sep_comm_l] at mem
    exact ⟨_,mem⟩
  · rw [sep_comm_l _ (wordAt (p+16) _), sep_comm_l _ (wordAt (p+16) _)] at mem
    exact ⟨_,mem⟩

private theorem slot_write {p : W} {r : RootEntry} {m : Mem 64} {R : Region}
    (bits : Nat) (mem : (slot p r ⋆ R) m) :
    (slot p {r with acc := bits} ⋆ R) (write m (p+8) (.ofNat 64 bits)) := by
  simp only [slot,liveSlot,sep_assoc] at mem ⊢
  rw [sep_comm_l] at mem ⊢
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ _

theorem uncons {base : W} {r : RootEntry} {rs : List RootEntry} {cap : Nat}
    {m : Mem 64} {R : Region} (fit : rs.length < cap)
    (mem : (heap base (r::rs) cap ⋆ R) m) : (heap base rs cap ⋆ R) m := by
  rw [heap,used,sep_assoc,sep_assoc, sep_comm_l, List.length_cons, top_next] at mem
  rw [heap, show cap - rs.length = cap - (rs.length+1) + 1 by omega, sep_assoc]
  rw [←sep_assoc _ (idleLive _ _)] at mem
  refine sep_mono (fun _ x => x) (fun _ hm => sep_mono (fun _ h => ?_) (fun _ x => x) hm) mem
  exact reserve_pop SpareLive.atMem 24 _ _ ⟨.ofNat 64 r.root,.ofNat 64 r.acc,.ofNat 64 r.entry⟩ _ h

def put (m : Mem 64) (p : W) (pos bits : Nat) :=
  write (write (write m (p+16) (.ofNat 64 bits)) p (.ofNat 64 pos)) (p+8) 0

theorem push {base : W} {rs : List RootEntry} {cap : Nat}
    {m : Mem 64} {R : Region} (pos bits : Nat) (fit : rs.length < cap)
    (mem : (heap base rs cap ⋆ R) m) :
    let p := top base rs.length
    ∃ x y z,
      Cell (p+16) z m ∧
      Cell p x (write m (p+16) (.ofNat 64 bits)) ∧
      Cell (p+8) y (write (write m (p+16) (.ofNat 64 bits)) p (.ofNat 64 pos)) ∧
      (heap base (⟨pos,0,bits⟩ :: rs) cap ⋆ R) (put m p pos bits) := by
  rw [heap, show cap - rs.length = cap - (rs.length+1) + 1 by omega,
      sep_assoc,sep_comm_l] at mem
  obtain ⟨⟨x,y,z⟩,h⟩ := reserve_take _ _ _ _ _ _ mem
  simp only [SpareLive.atMem, liveSlot, sep_assoc] at h
  rw [sep_comm_l _ (wordAt (_+16) _), sep_comm_l _ (wordAt (_+16) _)] at h
  have h₁ := Mem.storeInt_sep _ 8 _ _ _ ⟨h,Int.toBytes_length _ _⟩ (BitVec.ofNat 64 bits).toInt
  rw [sep_comm_l] at h₁
  have h₂ := Mem.storeInt_sep _ 8 _ _ _ ⟨h₁,Int.toBytes_length _ _⟩ (BitVec.ofNat 64 pos).toInt
  rw [sep_comm_l _ (wordAt (_+8) _), sep_comm_l _ (wordAt (_+8) _)] at h₂
  refine ⟨x,y,z,⟨_,h⟩,⟨_,h₁⟩,⟨_,h₂⟩,?_⟩
  simp only [heap, used, slot, liveSlot, sep_assoc, List.length_cons, top_next, put]
  rw [sep_comm_l, sep_comm_l (used base rs)]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨h₂,Int.toBytes_length _ _⟩ _

theorem difference {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b).msb = true ↔ a < b := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable {base : W} {target cap : Nat} {m : Mem 64} {R : Region}

theorem reduce (full : Nat) (fullFit : full < 2 ^ 64) (height : cap * 24 < 2 ^ 64) (lt : target < 2 ^ 63)
    (r : RootEntry) (rs : List RootEntry) (bits : Nat)
    (bitsFit : bits < 2 ^ 64) (fit : rs.length < cap) (small : ∀ x ∈ r :: rs, fits x)
    (mem : (heap base (r::rs) cap ⋆ R) m) :
    let result := merge target full (r :: rs) bits
    let out := result.1
    let found := result.2
    ∃ (q acc k : W), Fold base (.ofNat 64 target) m (top base rs.length) (.ofNat 64 bits) q k ∧
      Cell (q+8) acc m ∧ q + 24 = top base out.length ∧
      (k == BitVec.ofNat 64 full) = found ∧
      (heap base out cap ⋆ R) (write m (q+8) k) := by
  have access := mem
  rw [heap, used, sep_assoc, sep_assoc] at access
  obtain ⟨pos, mask, incoming⟩ := slot_read access
  obtain ⟨root,acc,entry⟩ := small _ List.mem_cons_self
  dsimp only
  rw [merge]
  split
  · rename_i h
    obtain ⟨lt',ne⟩ := h
    cases rs with
    | nil => contradiction
    | cons s ss =>
      have next := uncons fit mem
      obtain ⟨q,a,k,loop,cell,eq,found,post⟩ :=
        reduce full fullFit height lt s ss ((bits ||| r.acc) ||| r.entry)
          (Nat.or_lt_two_pow (Nat.or_lt_two_pow bitsFit acc) entry) (by simp at fit;omega)
          (fun x hx => small x (List.mem_cons_of_mem _ hx)) next
      refine ⟨q,a,k,.more mask (top_ne _ (by omega) (by simp)) pos ((difference lt root).mpr lt')
        incoming ?_,cell,eq,found,post⟩
      simp only [List.length_cons,top_next,BitVec.add_sub_cancel]
      simpa only [BitVec.ofNat_or] using loop
  · rename_i h
    have finish : Fold base (.ofNat 64 target) m (top base rs.length) (.ofNat 64 bits)
        (top base rs.length) (BitVec.ofNat 64 bits ||| BitVec.ofNat 64 r.acc) := by
      by_cases empty : rs = []
      · subst rs
        exact .last mask (top_zero _)
      · exact .keep mask (top_ne _ (by omega) (by simpa using empty)) pos
          (Bool.eq_false_iff.mpr (fun bad => h ⟨(difference lt root).mp bad,empty⟩))
    refine ⟨_,_,_,finish,mask,(top_next _ _).symm,?_,?_⟩
    · rw [← BitVec.ofNat_or]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt fullFit, Nat.mod_eq_of_lt (Nat.or_lt_two_pow bitsFit acc)]
    · rw [heap, used, sep_assoc, sep_assoc]
      rw [← BitVec.ofNat_or]
      exact slot_write _ access
termination_by rs.length

end GenericLasso.Interned.Cross.RootStack
