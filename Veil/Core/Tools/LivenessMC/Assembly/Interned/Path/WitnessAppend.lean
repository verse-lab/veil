module

public import WitnessQueue
import all Kraken.Separation

/-! The writable queue is a sequence of vertex and parent pointers.
The source is one row of the witness graph. Both are disjoint from the
membership tags and the visited stamps of all interned vertices. -/
@[expose] public section

namespace GenericLasso.Interned.Path
open GenericLace.Native Lasso Stack Std.ExtHashMap

set_option maxHeartbeats 3000000

def queue : W → List (W × W) → Mem 64 → Prop
  | _, [] => emp
  | p, (q,parent)::xs => wordAt p q ⋆ (wordAt (p+8) parent ⋆ queue (p+16) xs)

def store (m : Mem 64) (q stamp dst parent : W) :=
  write (write (write m q stamp) dst q) (dst+8) parent

def Accept (gen parent stamp tag old : W) := tag = gen ∧ (parent = 0 ∨ old ≠ stamp)
instance (gen parent stamp tag old : W) : Decidable (Accept gen parent stamp tag old) := by
  unfold Accept; infer_instance

inductive Transfer (gen parent stamp : W) : W → Nat → W → Mem 64 → Nat → Mem 64 → Prop
  | done {p d m} : Transfer gen parent stamp p 0 d m 0 m
  | skip {p d m n k out q tag old}
      (src : Cell p q m) (member : Cell (q+8) tag m) (status : Cell q old m)
      (no : ¬Accept gen parent stamp tag old)
      (rest : Transfer gen parent stamp (p+24) n d m k out) :
      Transfer gen parent stamp p (n+1) d m k out
  | keep {p d m n k out q tag old u v}
      (src : Cell p q m) (member : Cell (q+8) tag m) (status : Cell q old m)
      (ok : Accept gen parent stamp tag old)
      (key : Cell d u (write m q stamp))
      (link : Cell (d+8) v (write (write m q stamp) d q))
      (rest : Transfer gen parent stamp (p+24) n (d+16) (store m q stamp d parent) k out) :
      Transfer gen parent stamp p (n+1) d m (k+1) out

private theorem update {p a : W} {R : Mem 64 → Prop} {m : Mem 64} (b : W)
    (mem : (wordAt p a ⋆ R) m) : (wordAt p b ⋆ R) (write m p b) :=
  Mem.storeInt_sep _ 8 _ _ _ ⟨mem,Int.toBytes_length _ _⟩ _

private theorem append_one {q d old u v : W} {m : Mem 64} {R : Mem 64 → Prop}
    (stamp parent : W) (mem : (wordAt q old ⋆ (wordAt d u ⋆ (wordAt (d+8) v ⋆ R))) m) :
    Cell d u (write m q stamp) ∧ Cell (d+8) v (write (write m q stamp) d q) ∧
    (wordAt q stamp ⋆ (wordAt d q ⋆ (wordAt (d+8) parent ⋆ R))) (store m q stamp d parent) := by
  have v₁ := update stamp mem
  rw [sep_comm_l] at v₁
  refine ⟨⟨_,v₁⟩,?_⟩
  have v₂ := update q v₁
  rw [sep_comm_l _ (wordAt (d+8) _),sep_comm_l _ (wordAt (d+8) _)] at v₂
  refine ⟨⟨_,v₂⟩,?_⟩
  simpa only [store,sep_comm,sep_comm_l,sep_assoc] using update parent v₂

variable {σ : Type u} [BEq σ] [LawfulBEq σ] [Hashable σ]

def cells (ptr : σ → W) (parent : W) (kept : List σ) (slots : List (W × W)) :=
  kept.map (fun q => (ptr q,parent)) ++ slots.drop kept.length

theorem transfer (ptr : σ → W) (keys : List σ) (nd : keys.Nodup)
    (domain : Std.HashSet σ) (gen parent stamp : W) (tag seen : σ → W)
    (test : ∀ q ∈ keys, tag q = gen ↔ domain.contains q)
    (marking : σ → MarkSet) (xs : List σ) (slots : List (W × W)) (covered : xs ⊆ keys)
    (room : (enqueue domain parent stamp seen xs).2.length ≤ slots.length)
    {p d : W} {R : Mem 64 → Prop} {m : Mem 64}
    (mem : (row ptr marking p xs ⋆ (statusAt (fun q => ptr q+8) tag keys ⋆
       (statusAt ptr seen keys ⋆ (queue d slots ⋆ R)))) m) :
    let r := enqueue domain parent stamp seen xs
    ∃ out, Transfer gen parent stamp p xs.length d m r.2.length out ∧
      (row ptr marking p xs ⋆ (statusAt (fun q => ptr q+8) tag keys ⋆
       (statusAt ptr r.1 keys ⋆ (queue d (cells ptr parent r.2 slots) ⋆ R)))) out := by
  induction xs generalizing p d R m slots seen with
  | nil => exact ⟨m,.done,mem⟩
  | cons q qs ih =>
    have inside : q ∈ keys := covered List.mem_cons_self
    have tail : qs ⊆ keys := fun _ h => covered (List.mem_cons_of_mem _ h)
    obtain ⟨tags,here,_⟩ := focus (g := tag) (f := tag) nd inside (fun q => ptr q + 8)
      (fun _ _ => rfl)
    obtain ⟨others,seenHere,seenNext⟩ := focus (g := mark stamp q seen) (f := seen) nd inside ptr
      (fun y ne => by simp [mark,ne])
    have read := mem
    rw [row,here,seenHere] at read
    simp only [sep_assoc] at read
    have src : Cell p (ptr q) m := ⟨_,read⟩
    repeat rw [sep_comm_l _ (wordAt (ptr q+8) _)] at read
    have label : Cell (ptr q+8) (tag q) m := ⟨_,read⟩
    repeat rw [sep_comm_l _ (wordAt (ptr q) _)] at read
    have status : Cell (ptr q) (seen q) m := ⟨_,read⟩
    let input := wordAt p (ptr q) ⋆
      (wordAt (p+8) (lo (marking q)) ⋆ wordAt (p+16) (hi (marking q)))
    by_cases accept : Accept gen parent stamp (tag q) (seen q)
    · have good := And.intro ((test _ inside).mp accept.1) accept.2
      rw [enqueue,ite_eq_left good] at room ⊢
      cases slots with
      | nil => simp at room
      | cons slot slots =>
        obtain ⟨u,v⟩ := slot
        let rest := row ptr marking (p+24) qs ⋆ (statusAt (fun q => ptr q+8) tag keys ⋆
          (others ⋆ (queue (d+16) slots ⋆ (input ⋆ R))))
        have ready : (wordAt (ptr q) (seen q) ⋆ (wordAt d u ⋆ (wordAt (d+8) v ⋆ rest))) m := by
          refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P m) ?_) mem
          rw [row,queue,seenHere]; unfold rest input; ac_rfl
        obtain ⟨key,link,post⟩ := append_one stamp parent ready
        have fresh : mark stamp q seen q = stamp := by simp [mark]
        let saved := wordAt d (ptr q) ⋆ (wordAt (d+8) parent ⋆ (input ⋆ R))
        obtain ⟨out,run,hout⟩ := ih (mark stamp q seen) slots tail (Nat.le_of_succ_le_succ room)
          (p := p+24) (d := d+16) (R := saved) (m := _) (by
            refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P _) ?_) post
            rw [seenNext,fresh];unfold rest saved;ac_rfl)
        refine ⟨out,.keep src label status accept key link run,?_⟩
        refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P out) ?_) hout
        simp only [cells,List.map_cons,List.cons_append,List.length_cons,List.drop_succ_cons,
          queue,row,saved,input]
        ac_rfl
    · have no : ¬ (domain.contains q ∧ (parent = 0 ∨ seen q ≠ stamp)) :=
        fun h => accept ⟨(test _ inside).mpr h.1,h.2⟩
      rw [enqueue,ite_eq_right no] at room ⊢
      obtain ⟨out,run,hout⟩ := ih seen slots tail room (p := p+24) (d := d) (R := input ⋆ R)
        (m := m) (by
          refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P m) ?_) mem
          rw [row];unfold input;ac_rfl)
      refine ⟨out,.skip src label status accept run,?_⟩
      refine Eq.mp (congrArg (fun P : Mem 64 → Prop => P out) ?_) hout
      rw [row];unfold input;ac_rfl

end GenericLasso.Interned.Path
