module

public import SccProgram
public import SccRun

/-!
For the generic SCC program, one computation at base address zero proves
the result at every address where the table fits in the caller's memory.
-/

@[expose] public section

namespace GenericLasso.SCC
open GenericLace.Native GenericLasso.Packed Std.ExtHashMap

private def shift (b : W) (r : Reg) : Reg := {r with b := b + r.b}

private def relocatable : Op → Prop
  | .calc f => ∀ b r, f (shift b r) = shift b (f r)
  | @Op.branch test _ _ => ∀ b r, test (shift b r) ↔ test r
  | .load p f =>
    (∀ b r, p (shift b r) = b + p r) ∧ (∀ b r w, f (shift b r) w = shift b (f r w))
  | .store p val =>
    (∀ b r, p (shift b r) = b + p r) ∧ (∀ b r, val (shift b r) = val r)
  | _ => True

private theorem fixed : ∀ op ∈ program, relocatable op := by
  simp only [program, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' constructor
  all_goals intro b r; first | rfl | exact fun _ => rfl | simp [shift, addr, BitVec.add_assoc]

private theorem slot_shift (b p : W) : slot b (b + p) = slot 0 p := by
  rw [slot, slot, BitVec.add_comm b, BitVec.add_sub_cancel]
  simp

private theorem location_shift (b p : W) (i : Nat) :
    b + p = location b i ↔ p = location 0 i := by
  simp [location]

variable {edges : Edges} {fuel pc : Nat} {r : Reg} {words : Array W}

private theorem move_table (b : W) :
    run program edges b fuel pc (shift b r) words = run program edges 0 fuel pc r words := by
  induction fuel generalizing pc r words with
  | zero => rfl
  | succ fuel ih =>
    rw [run, run]
    cases hp : program[pc]? with
    | none => rfl
    | some op =>
      have h := fixed op (List.mem_of_getElem? hp)
      cases op with
      | «calc» f =>
        dsimp only
        rw [h]
        exact ih
      | branch test target =>
        dsimp only
        simp only [show ∀ b r, test (shift b r) ↔ test r from h]
        exact ih
      | load p f =>
        obtain ⟨ptr, write⟩ := h
        simp only [ptr, slot_shift, location_shift, write]
        split
        · exact ih
        rfl
      | store p val =>
        obtain ⟨ptr, read⟩ := h
        simp only [ptr, slot_shift, location_shift, read]
        split
        · exact ih
        rfl
      | jump _ => exact ih
      | edge => exact ih (r := {r with x := edges r.x r.y, y := 0})
      | ret => rfl

/-- The caller passes a pointer to the word table, one encoded root, and the
last sequence number from previous roots (initially one). -/
def initial (base root count : W) : Reg := ⟨base, root, count, 0, 0, 0, 0, 0, 0⟩

variable {S : Type} {d : CPU S} {out : Result} {s : S}
  {base root count : W} {m : Mem 64} {R : Mem 64 → Prop}

variable {n a i j x y : W}

-- The initial table read branches to either "done" or "push". The former
-- returns without inspecting any scratch register. The latter overwrites
-- all of them before reading them, in its first thirteen instructions.
private theorem from_push :
    run program edges 0 fuel 4 ⟨0,root,0,count,a,i,j,x,y⟩ words =
      run program edges 0 fuel 4 ⟨0,root,0,count,0,0,j,0,0⟩ words := by
  rcases fuel with _|_|_|_|_|_|_|_|_|_|_|_|_|fuel <;> rfl

private theorem from_done :
    run program edges 0 fuel 66 ⟨0,root,0,count,a,i,j,x,y⟩ words =
      run program edges 0 fuel 66 ⟨0,root,0,count,0,0,j,0,0⟩ words := by
  rcases fuel with _|_|_|fuel <;> rfl

private theorem from_seen :
    run program edges 0 fuel 3 ⟨0,root,0,count,a,i,j,x,y⟩ words =
      run program edges 0 fuel 3 ⟨0,root,0,count,0,0,j,0,0⟩ words := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [run, run, show program[3]? = some op3 by rfl]
    dsimp only [op3]
    split
    · exact from_done
    exact from_push

private theorem scratch :
    run program edges 0 fuel 0 ⟨0,root,count,n,a,i,j,x,y⟩ words =
      run program edges 0 fuel 0 (initial 0 root count) words := by
  rcases fuel with _|_|_|fuel
  · rfl
  · rfl
  · rfl
  simp only [run, show program[0]? = some op0 by rfl, show program[1]? = some op1 by rfl,
    show program[2]? = some op2 by rfl, op0, op1, op2, initial]
  split
  · rename_i h
    erw [dite_eq_left h]
    exact from_seen
  · rename_i h
    erw [dite_eq_right h]

/-- Execute the checker using only the three argument registers. The remaining
registers are unconstrained, and the caller chooses the table address. -/
theorem Implements.callWithPrivate {I : Mem 64 → Prop} (impl : Implements d edges program I)
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out)
    (start : d.atOp 0 ⟨base,root,count,n,a,i,j,x,y⟩ m s) (memory : (wordsAt base words.toList ⋆ (R ⋆ I)) m) :
    Eventually d.step (Exit d base out (R ⋆ I)) s := by
  have move := move_table (edges := edges) (fuel := fuel) (pc := 0)
    (r := ⟨0,root,count,n,a,i,j,x,y⟩) (words := words) base
  simp [shift] at move
  exact impl.execute (move.trans (scratch.trans ok)) start memory

theorem Implements.call (impl : Implements d edges program)
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out)
    (start : d.atOp 0 ⟨base,root,count,n,a,i,j,x,y⟩ m s) (memory : (wordsAt base words.toList ⋆ R) m) :
    Eventually d.step (Exit d base out R) s := by
  have framed : (wordsAt base words.toList ⋆ (R ⋆ emp)) m := by simpa only [sep_emp]
  simpa only [sep_emp] using impl.callWithPrivate ok start framed

theorem Implements.invoke (impl : Implements d edges program)
    (ok : run program edges 0 fuel 0 (initial 0 root count) words = some out)
    (start : d.atOp 0 (initial base root count) m s) (memory : (wordsAt base words.toList ⋆ R) m) :
    Eventually d.step (Exit d base out R) s :=
  impl.call ok start memory

end GenericLasso.SCC
