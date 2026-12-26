module

public import DfsLoop
public import Lasso.InternNat.Check

/-!
Adapted from Lasso's dfsGoM (Apache-2.0).
Run Lasso's interned Streett DFS through the request loop. The handler
owns the table, DFS stack and Streett data. The loop decides which
operation to request next, including when to stop.
-/

@[expose] public section

namespace GenericLasso.Interned

open Lasso Lasso.InternNat

namespace Dfs

/-- Payload retained between reading a successor and updating or pushing it. -/
inductive Pending where
  | none
  | live (marks : Std.HashSet Nat) (pos : Nat)
  | fresh (marks : Std.HashSet Nat) (dest : Vertex)

structure Search (τ : Type) where
  m : St τ
  aux : StreettAuxF Vertex
  stack : List (Frame Vertex Nat)
  edge : Pending := .none

abbrev Result (τ : Type) :=
  Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ

variable {τ : Type} (cs : CompiledSpec Vertex (Std.HashSet Nat)) (regions : Nat)
  (expand : St τ → Vertex → Expansion Vertex × St τ)

def inspect (s : Search τ) : Search τ × UInt64 :=
  match s.stack with
  | [] => (s, 0)
  | f :: _ => (s, if f.val.idx < f.val.succ.size then 1 else 2)

def readEdge (s : Search τ) : Search τ × UInt64 :=
  match s.stack with
  | [] => (s, 0)
  | ⟨step, hs⟩ :: rest =>
    if h : step.idx < step.succ.size then
      let d := step.succ[step.idx]
      let marks := step.succMarks[step.idx]'(by omega)
      let stack : List (Frame Vertex Nat) := ⟨{ step with idx := step.idx + 1 }, hs⟩ :: rest
      match (streettOpsP cs regions).getStatus s.aux d with
      | .dead => ({ s with stack }, 0)
      | .live pos => ({ s with stack, edge := .live marks pos }, 1)
      | .unknown => ({ s with stack, edge := .fresh marks d }, 2)
    else (s, 0)

def update (s : Search τ) : Search τ × UInt64 :=
  match s.edge with
  | .live marks pos =>
    let (aux, found) := (streettOpsP cs regions).update s.aux marks pos
    ({ s with aux, edge := .none }, if found then 1 else 0)
  | _ => (s, 0)

def push (s : Search τ) : Search τ × UInt64 :=
  match s.edge with
  | .fresh marks d =>
    let (aux, pos) := (streettOpsP cs regions).push s.aux d marks
    let (⟨e, he⟩, m) := expand s.m d
    let frame : Frame Vertex Nat :=
      ⟨{ state := d, pos, acc := marksToBitmask marks, succ := e.1,
         succMarks := e.2.1, succOpts := e.2.2, idx := 0 }, he⟩
    (⟨m, aux, frame :: s.stack, .none⟩, 0)
  | _ => (s, 0)

def pop (s : Search τ) : Search τ × UInt64 :=
  match s.stack with
  | [] => (s, 0)
  | f :: rest =>
    let (aux, found) := (streettOpsP cs regions).pop (fun _ => #[])
      (fun _ _ => Std.HashSet.emptyWithCapacity 0) s.aux f.val
    -- A witness includes the frame that completed the accepting component.
    if found then ({ s with aux }, 1) else ({ s with aux, stack := rest }, 0)

/-- One operation requested by the loop. Only a push calls the expansion function. -/
def handler : Handler (Search τ) := fun s request =>
  if request = 0 then inspect s
  else if request = 1 then readEdge cs regions s
  else if request = 2 then update cs regions s
  else if request = 3 then push cs regions expand s
  else pop cs regions s

def finish (r : Search τ × UInt64) : Result τ :=
  let (s, found) := r
  let witness := if found = 0 then none else
    s.stack.head?.map fun f => (f.val.state, (s.stack.map (·.val.state)).reverse)
  (witness, s.aux, s.m)

end Dfs

open Dfs

/-- Run a supplied request loop on Lasso's DFS data, starting at frame inspection. -/
def dfsWith (loop : Loop) {τ : Type} (cs : CompiledSpec Vertex (Std.HashSet Nat))
    (regions : Nat) (expand : St τ → Vertex → Expansion Vertex × St τ)
    (m : St τ) (aux : StreettAuxF Vertex) (stack : List (Frame Vertex Nat)) :
    Option (Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ) :=
  (loop (handler cs regions expand) ⟨m, aux, stack, .none⟩ 0).map finish

variable {τ : Type} (cs : CompiledSpec Vertex (Std.HashSet Nat)) (regions : Nat)
  (expand : St τ → Vertex → Expansion Vertex × St τ)

/-- The Lean specification of the loop, ready to compare with the native implementation. -/
def dfs (m : St τ) (aux : StreettAuxF Vertex) (stack : List (Frame Vertex Nat)) :
    Option (Option (Vertex × List Vertex) × StreettAuxF Vertex × St τ) :=
  dfsWith (@run) cs regions expand m aux stack

/-! ## One iteration of the request loop

From request 0 the loop reaches request 0 again or halts in at most
three operations. Factoring out that finite part lets us compare two
partial fixpoints without assuming either search terminates.
-/

private inductive Jump (S : Type) where
  | again (s : S)
  | halt (r : S × UInt64)

section Loop

variable {S R : Type} (op : Handler S) (read : S × UInt64 → R)

private noncomputable def Jump.eval (read : S × UInt64 → R) (k : S → Option R) : Jump S → Option R
  | .again s => k s
  | .halt r => some (read r)

-- Request 0 is the boundary between iterations. Apart from request 1,
-- all other requests either halt or reach that boundary after one operation.
private noncomputable def last (s : S) (q : UInt64) : Jump S :=
  if q = 0 then .again s
  else if q = 5 then .halt (s, 0)
  else if q = 6 then .halt (s, 1)
  else
    let (s', a) := op s q
    if dispatch q a = 0 then .again s' else .halt (s', 1)

private noncomputable def resume (s : S) (q : UInt64) : Jump S :=
  if q = 1 then
    let (s', a) := op s q
    last op s' (dispatch q a)
  else last op s q

private noncomputable def round (s : S) : Jump S :=
  let (s', a) := op s 0
  resume op s' (dispatch 0 a)

private theorem dispatch_last {q : UInt64} (h0 : q ≠ 0) (h1 : q ≠ 1) (a : UInt64) :
    dispatch q a = 0 ∨ dispatch q a = 6 := by
  simp only [dispatch, h0, h1, ite_false]
  split <;> simp
  exact Decidable.em _

private theorem dispatch_edge (a : UInt64) : dispatch 1 a ≠ 1 := by
  simp only [dispatch, UInt64.zero_ne_one.symm, ite_false, ite_true]
  split <;> simp
  split <;> simp

private theorem resume_step {s t : S} {q a : UInt64} (h0 : q ≠ 0) (h5 : q ≠ 5) (h6 : q ≠ 6)
    (hop : op s q = (t, a)) : resume op s q = resume op t (dispatch q a) := by
  by_cases h1 : q = 1
  · have ne : dispatch q a ≠ 1 := h1.symm ▸ dispatch_edge a
    simp only [resume, ite_eq_left h1, hop, ite_eq_right ne]
  rcases dispatch_last h0 h1 a with hd | hd <;>
    simp [resume, last, h0, h1, h5, h6, hop, hd]

private theorem run_last (s : S) (q : UInt64) (h1 : q ≠ 1) :
    (run op s q).map read = Jump.eval read (fun t => (run op t 0).map read) (last op s q) := by
  by_cases h0 : q = 0
  · simp [last, h0, Jump.eval]
  rw [run.eq_def]
  by_cases h5 : q = 5
  · simp [last, h5, Jump.eval]
  by_cases h6 : q = 6
  · simp [last, h6, Jump.eval]
  rcases hop : op s q with ⟨t, a⟩
  rcases dispatch_last h0 h1 a with hd | hd
  · simp [last, h0, h5, h6, hop, hd, Jump.eval]
  · have halt : run op t 6 = some (t, 1) := by rw [run.eq_def]; rfl
    simp [last, h0, h5, h6, hop, hd, halt, Jump.eval]

private theorem run_resume (s : S) (q : UInt64) :
    (run op s q).map read = Jump.eval read (fun t => (run op t 0).map read) (resume op s q) := by
  by_cases h1 : q = 1
  · subst q
    rw [run.eq_def]
    rcases hop : op s 1 with ⟨t, a⟩
    simp [resume, hop]
    exact run_last op read t (dispatch 1 a) (dispatch_edge a)
  simp only [resume, ite_eq_right h1]
  exact run_last op read s q h1

private theorem run_round (s : S) :
    (run op s 0).map read = Jump.eval read (fun t => (run op t 0).map read) (round op s) := by
  rw [run.eq_def]
  rcases hop : op s 0 with ⟨t, a⟩
  simp [round, hop]
  exact run_resume op read t (dispatch 0 a)

private theorem run_sound (k : S → Option R)
    (fixed : ∀ s, k s = Jump.eval read k (round op s)) (s : S) (r : S × UInt64)
    (h : run op s 0 = some r) : k s = some (read r) := by
  suffices all : ∀ s q r, run op s q = some r →
      Jump.eval read k (resume op s q) = some (read r) by
    simpa [resume, last, Jump.eval] using all s 0 r h
  refine run.partial_correctness op
    (fun s q r => Jump.eval read k (resume op s q) = some (read r)) ?_
  intro run' ih x q y hy
  by_cases h5 : q = 5
  · simp [h5] at hy
    subst y
    simp [h5, resume, last, Jump.eval]
  by_cases h6 : q = 6
  · simp [h6] at hy
    subst y
    simp [h6, resume, last, Jump.eval]
  rcases hop : op x q with ⟨t, a⟩
  simp only [ite_eq_right h5, ite_eq_right h6, hop] at hy
  have next := ih _ _ _ hy
  by_cases h0 : q = 0
  · subst q
    simp [resume, last, Jump.eval]
    rw [fixed x]
    simpa only [round, hop] using next
  rw [resume_step op h0 h5 h6 hop]
  exact next

end Loop

/-! ## Exact agreement with the interned DFS -/

private noncomputable def model (s : Search τ) : Option (Result τ) :=
  dfsGoM (streettOpsP cs regions) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0)
    expand s.m s.aux s.stack

private theorem model_round (s : Search τ) :
    model cs regions expand s =
      Jump.eval finish (model cs regions expand) (round (handler cs regions expand) s) := by
  obtain ⟨m, aux, stack, edge⟩ := s
  unfold model
  rw [dfsGoM.eq_def]
  cases stack with
  | nil => rfl
  | cons f rest =>
    obtain ⟨step, hs⟩ := f
    by_cases h : step.idx < step.succ.size
    · simp [round, handler, inspect, resume, last, readEdge, dispatch, h]
      cases hgs : (streettOpsP cs regions).getStatus aux step.succ[step.idx] with
      | dead => rfl
      | live pos =>
        rcases hu : (streettOpsP cs regions).update aux (step.succMarks[step.idx]'(by omega)) pos
          with ⟨aux', found⟩
        cases found <;> simp [update, hu, Jump.eval, finish]
      | unknown =>
        rcases hp : (streettOpsP cs regions).push aux step.succ[step.idx]
          (step.succMarks[step.idx]'(by omega)) with ⟨aux', pos⟩
        rcases hx : expand m step.succ[step.idx] with ⟨⟨e, he⟩, m'⟩
        simp [push, hp, hx, Jump.eval]
    · rcases hp : (streettOpsP cs regions).pop (fun _ => #[])
        (fun _ _ => Std.HashSet.emptyWithCapacity 0) aux step with ⟨aux', found⟩
      cases found <;> simp [round, handler, inspect, resume, last, pop, dispatch, h, hp, Jump.eval, finish]

private theorem model_complete :
    ∀ (m : St τ) (aux : StreettAuxF Vertex) (stack : List (Frame Vertex Nat)) (r : Result τ),
      dfsGoM (streettOpsP cs regions) (fun _ => #[]) (fun _ _ => Std.HashSet.emptyWithCapacity 0)
        expand m aux stack = some r →
      ∀ edge, (run (handler cs regions expand) ⟨m, aux, stack, edge⟩ 0).map finish = some r := by
  refine dfsGoM.partial_correctness (streettOpsP cs regions) (fun _ => #[])
    (fun _ _ => Std.HashSet.emptyWithCapacity 0) expand
    (fun m aux stack r => ∀ edge,
      (run (handler cs regions expand) ⟨m, aux, stack, edge⟩ 0).map finish = some r) ?_
  intro go ih m aux stack r hr edge
  rw [run_round]
  cases stack with
  | nil => exact hr
  | cons f rest =>
    obtain ⟨step, hs⟩ := f
    by_cases h : step.idx < step.succ.size
    · simp [round, handler, inspect, resume, last, readEdge, dispatch, h] at hr ⊢
      cases hgs : (streettOpsP cs regions).getStatus aux step.succ[step.idx] with
      | dead =>
        simp only [hgs] at hr
        exact ih _ _ _ _ hr _
      | live pos =>
        rcases hu : (streettOpsP cs regions).update aux (step.succMarks[step.idx]'(by omega)) pos
          with ⟨aux', found⟩
        cases found <;> simp [hgs, update, hu, Jump.eval, finish, -Option.map_eq_some_iff] at hr ⊢
        · exact ih _ _ _ _ hr _
        · exact hr
      | unknown =>
        rcases hp : (streettOpsP cs regions).push aux step.succ[step.idx]
          (step.succMarks[step.idx]'(by omega)) with ⟨aux', pos⟩
        rcases hx : expand m step.succ[step.idx] with ⟨⟨e, he⟩, m'⟩
        simp [hgs, push, hp, hx, Jump.eval, -Option.map_eq_some_iff] at hr ⊢
        exact ih _ _ _ _ hr _
    · rcases hp : (streettOpsP cs regions).pop (fun _ => #[])
        (fun _ _ => Std.HashSet.emptyWithCapacity 0) aux step with ⟨aux', found⟩
      cases found <;> simp [round, handler, inspect, resume, last, pop, dispatch, h, hp, Jump.eval, finish,
        -Option.map_eq_some_iff] at hr ⊢
      · exact ih _ _ _ _ hr _
      · exact hr

/-- For every starting stack, the request loop has exactly the result of
Lasso's DFS. This includes the returned witness, all Streett bookkeeping,
the intern table and expansion count, and divergence. -/
theorem dfs_eq (m : St τ) (aux : StreettAuxF Vertex) (stack : List (Frame Vertex Nat)) :
    dfs cs regions expand m aux stack =
      dfsGoM (streettOpsP cs regions) (fun _ => #[])
        (fun _ _ => Std.HashSet.emptyWithCapacity 0) expand m aux stack := by
  apply Option.ext
  intro r
  constructor
  · intro h
    obtain ⟨result, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact run_sound _ _ _ (model_round cs regions expand) _ _ hr
  · intro h
    exact model_complete cs regions expand m aux stack r h .none

end GenericLasso.Interned
