module

public import SccMachine
import all Kraken.Separation

/-!
Run the SCC instructions over an array of 64-bit words. Each access is checked
for alignment and bounds. A successful evaluation therefore supplies all of
the memory obligations of the Kraken simulation, in any disjoint caller frame.
-/

@[expose] public section

namespace GenericLasso.SCC
open GenericLace.Native GenericLasso.Packed Std.ExtHashMap

structure Result where
  v : W
  t : W
  words : Array W
  deriving DecidableEq, Repr

def slot (base p : W) : Nat := (p - base).toNat / 8

def location (base : W) (i : Nat) : W := base + .ofNat 64 (8 * i)

/-- Interpret one instruction per unit of fuel. Failure includes running out of
fuel, invalid control flow, misaligned addresses and out-of-bounds accesses.
The runnable input program consists solely of operations and the edge function. -/
def run (program : List Op) (edges : Edges) (base : W) :
    Nat → Nat → Reg → Array W → Option Result
  | 0, _, _, _ => none
  | fuel+1, pc, r, words =>
    match program[pc]? with
    | none => none
    | some (.calc f) => run program edges base fuel (pc+1) (f r) words
    | some (@Op.branch test _dec target) =>
      run program edges base fuel (if test r then target else pc+1) r words
    | some (.jump target) => run program edges base fuel target r words
    | some (.load p f) =>
      if h : slot base (p r) < words.size ∧ p r = location base (slot base (p r)) then
        run program edges base fuel (pc+1) (f r (getElem words (slot base (p r)) h.1)) words
      else none
    | some (.store p val) =>
      if h : slot base (p r) < words.size ∧ p r = location base (slot base (p r)) then
        run program edges base fuel (pc+1) r (words.set (slot base (p r)) (val r) h.1)
      else none
    | some .edge =>
      run program edges base fuel (pc+1) {r with x := edges r.x r.y, y := 0} words
    | some .ret => some ⟨r.v, r.t, words⟩

private theorem next_location (base : W) (i : Nat) :
    location base (i+1) = location (base+8) i := by
  rw [location, location, Nat.mul_succ, Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

private theorem focus {xs : List W} {i : Nat} {w : W}
    (h : xs[i]? = some w) (base val : W) :
    ∃ F, wordsAt base xs = wordAt (location base i) w ⋆ F ∧
      wordsAt base (xs.set i val) = wordAt (location base i) val ⋆ F := by
  induction xs generalizing i base with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp at h
      subst w
      exact ⟨wordsAt (base+8) xs, by simp [location, wordsAt], by simp [location, wordsAt]⟩
    | succ i =>
      obtain ⟨F, before, after⟩ := ih (List.getElem?_cons_succ ▸ h) (base+8)
      refine ⟨wordAt base x ⋆ F, ?_, ?_⟩
      · rw [next_location, wordsAt, before, sep_comm_l]
      · rw [next_location, List.set_cons_succ, wordsAt, after, sep_comm_l]

variable {base : W} {words : Array W} {m : Mem 64} {R : Mem 64 → Prop}

private theorem access {p : W} (memory : (wordsAt base words.toList ⋆ R) m)
    (h : slot base p < words.size ∧ p = location base (slot base p)) (val : W) :
    Cell p (getElem words (slot base p) h.1) m ∧
    (wordsAt base (words.set (slot base p) val h.1).toList ⋆ R) (m.storeInt p 8 val.toInt) := by
  obtain ⟨F, before, after⟩ := focus (xs := words.toList)
    (Array.getElem?_toList.trans (Array.getElem?_eq_getElem h.1)) base val
  simp only [← h.2] at before after
  rw [before, sep_assoc] at memory
  refine ⟨⟨_, memory⟩, ?_⟩
  rw [Array.toList_set, after, sep_assoc]
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨memory, Int.toBytes_length _ _⟩ _

variable {S : Type} {d : CPU S} {edges : Edges} {program : List Op}
  {fuel pc : Nat} {r : Reg} {out : Result} {s : S}

/-- Two return values, the entire final table and the unchanged caller frame. -/
def Exit (d : CPU S) (base : W) (out : Result) (R : Mem 64 → Prop) (s : S) : Prop :=
  ∃ m, d.exit out.v out.t m s ∧ (wordsAt base out.words.toList ⋆ R) m

/-- Compose individual instruction simulations for a complete execution.
The interpreter's fuel is an upper bound on abstract instructions, independent
of the number of ISA instructions in each block or model call. -/
theorem Implements.execute {I : Mem 64 → Prop} (impl : Implements d edges program I)
    (ok : run program edges base fuel pc r words = some out)
    (start : d.atOp pc r m s) (memory : (wordsAt base words.toList ⋆ (R ⋆ I)) m) :
    Eventually d.step (Exit d base out (R ⋆ I)) s := by
  induction fuel generalizing pc r words m s with
  | zero => simp [run] at ok
  | succ fuel ih =>
    rw [run] at ok
    cases hp : program[pc]? with
    | none => simp [hp] at ok
    | some op =>
      have step := impl pc op hp
      rw [hp] at ok
      cases op with
      | «calc» _ | branch _ _ | jump _ =>
        refine eventually_trans _ _ _ _ (step r m s start) ?_
        exact fun _ st => ih ok st memory
      | edge =>
        -- Give the provider its private region, keeping the complete
        -- table and the rest of the caller's memory in the frame.
        rw [← sep_assoc] at memory
        refine eventually_trans _ _ _ _ (step r m s start _ memory) ?_
        rintro _ ⟨_, st, mem⟩
        rw [sep_assoc] at mem
        exact ih ok st mem
      | load p f =>
        dsimp only at ok
        split at ok
        · rename_i h
          refine eventually_trans _ _ _ _ (step r m s _ start (access memory h 0).1) ?_
          exact fun _ st => ih ok st memory
        contradiction
      | store p val =>
        dsimp only at ok
        split at ok
        · rename_i h
          obtain ⟨cell, written⟩ := access memory h (val r)
          refine eventually_trans _ _ _ _ (step r m s _ start cell) ?_
          exact fun _ st => ih ok st written
        contradiction
      | ret =>
        cases Option.some.inj ok
        exact eventually_weaken _ _ _ _ (fun _ st => ⟨m, st, memory⟩) (step r m s start)

end GenericLasso.SCC
