module

public import Driver
public import Lasso.InternNat.Check
import all Lasso.InternNat.Check
import all Lasso.SCC.StreettPruneFastP
import all Kraken.Separation

@[expose] public section

namespace GenericLasso.Interned.Dispatch
open GenericLace.Native Lasso Lasso.InternNat Std.ExtHashMap

/-- A cursor is two words (index and size). Edges are two words each:
a pointer to the target's status and the retained option bits. -/
structure Input where
  cursor : W
  edges : W
  ptr : W
  idx : W
  size : W
  status : W
  low : W
  pos : W
  mask : W
  full : W

namespace Input

def next (i : Input) : W := if i.idx = i.size then i.idx else i.idx + 1

def raw (i : Input) : W := if i.idx = i.size then 0 else i.status

/-- Action numbers: push, skip, update, merge, close, discard. -/
def action (i : Input) : W :=
  if i.idx = i.size then
    if i.low ≠ i.pos then 3 else if i.mask ≠ i.full then 5 else 4
  else
    if i.status = 0 then 0 else if i.status + 1 = 0 then 1 else 2

/-- Exhausted frames need no readable successor or target cell. -/
def memory (i : Input) (index : W) : Mem 64 → Prop :=
  wordAt i.cursor index ⋆ wordAt (i.cursor + 8) i.size ⋆
    (if i.idx = i.size then emp
     else wordAt (i.edges + (i.idx <<< 4)) i.ptr ⋆ wordAt i.ptr i.status)

theorem access {i : Input} {m : Mem 64} {R : Mem 64 → Prop}
    (h : (i.memory i.idx ⋆ R) m) :
    Cell i.cursor i.idx m ∧ Cell (i.cursor + 8) i.size m ∧
    (if i.idx = i.size then (i.memory i.next ⋆ R) m
     else Cell (i.edges + (i.idx <<< 4)) i.ptr m ∧ Cell i.ptr i.status m ∧
       (i.memory i.next ⋆ R) (write m i.cursor (i.idx + 1))) := by
  simp only [memory, sep_assoc] at h ⊢
  refine ⟨⟨_, h⟩, ?_, ?_⟩
  · rw [sep_comm_l] at h
    exact ⟨_, h⟩
  split
  · rename_i done
    simpa only [next, done, ite_true] using h
  rename_i more
  simp only [next, more, ite_false, sep_assoc] at h ⊢
  refine ⟨?_, ?_, Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ _⟩
  · rw [sep_comm_l _ (wordAt _ i.ptr), sep_comm_l _ (wordAt _ i.ptr)] at h
    exact ⟨_, h⟩
  · rw [sep_comm_l _ (wordAt _ i.status), sep_comm_l _ (wordAt _ i.status),
        sep_comm_l _ (wordAt _ i.status)] at h
    exact ⟨_, h⟩

end Input

abbrev Routine := Input → W → W → Prop

def Computes (returns : Routine) : Prop :=
  ∀ i : Input, returns i i.action i.raw

inductive Action (State : Type u) where
  | push (target : State) (marks : Std.HashSet Nat)
  | skip
  | update (pos : Nat) (marks : Std.HashSet Nat)
  | merge
  | close
  | discard

def Action.code : Action State → W
  | .push .. => 0
  | .skip => 1
  | .update .. => 2
  | .merge => 3
  | .close => 4
  | .discard => 5

def Action.raw : Action State → W
  | .skip => -1
  | .update p _ => .ofNat 64 (p + 1)
  | _ => 0

def tag : DFSStatusP Nat → W
  | .dead => -1
  | .live p => .ofNat 64 (p + 1)
  | .unknown => 0

variable {State : Type u} {L : Type w} {μ : Type x}
  [BEq State] [Hashable State] [Inhabited State] [LawfulBEq State] [LawfulHashable State]
  (cs : CompiledSpec State L) (cr : Nat)
  (aux : StreettAuxF State) (frame : Frame State Nat) (low mask : Nat)

/-- The target cell is only observed for an in-range successor. -/
def status : DFSStatusP Nat :=
  if h : frame.val.idx < frame.val.succ.size then
    (streettOpsP cs cr).getStatus aux frame.val.succ[frame.val.idx]
  else .unknown

def input (cursor edges ptr : W) : Input :=
  { cursor, edges, ptr
    idx := .ofNat 64 frame.val.idx
    size := .ofNat 64 frame.val.succ.size
    status := tag (status cs cr aux frame)
    low := .ofNat 64 low
    pos := .ofNat 64 frame.val.pos
    mask := .ofNat 64 mask
    full := .ofNat 64 (fullAccMask cs.numMarks) }

def select : Action State :=
  if h : frame.val.idx < frame.val.succ.size then
    let marks := frame.val.succMarks[frame.val.idx]'(by rw [frame.property]; exact h)
    match status cs cr aux frame with
    | .dead => .skip
    | .live p => .update p marks
    | .unknown => .push frame.val.succ[frame.val.idx] marks
  else if low ≠ frame.val.pos then .merge
  else if mask ≠ fullAccMask cs.numMarks then .discard
  else .close

variable (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
  (expand : μ → State → Expansion State × μ) (m : μ) (rest : List (Frame State Nat))

/-- The continuation selected by each machine action. Only a full-mask
root invokes Lasso's SCC scan. Expansion threads the actual interning table. -/
def resume (action : Action State) :
    Option (Option (State × List State) × StreettAuxF State × μ) :=
  let step := frame.val
  let ops := streettOpsP cs cr
  let go := dfsGoM ops succs edgeMarks expand
  let advanced : List (Frame State Nat) :=
    ⟨{ step with idx := step.idx + 1 }, frame.property⟩ :: rest
  let retained := { aux with
    dstack := aux.dstack.pop
    liveSuccs := aux.liveSuccs.setIfInBounds step.pos step.succ
    liveOpts := aux.liveOpts.setIfInBounds step.pos step.succOpts }
  match action with
  | .skip => go m aux advanced
  | .push d marks =>
    let (aux', pos') := ops.push aux d marks
    let (⟨e, he⟩, m') := expand m d
    let child : Frame State Nat :=
      ⟨{ state := d, pos := pos', acc := marksToBitmask marks, succ := e.1,
         succMarks := e.2.1, succOpts := e.2.2, idx := 0 }, he⟩
    go m' aux' (child :: advanced)
  | .update p marks => go m (streettUpdateP cs.numMarks aux marks p).1 advanced
  | .merge =>
    let stack := match retained.dstack.back? with
      | none => retained.dstack
      | some (pl, pm) =>
        retained.dstack.pop.push (min pl low, pm ||| step.acc ||| mask ||| (1 <<< cs.numMarks))
    go m { retained with dstack := stack } rest
  | .discard =>
    let (live, liveIndex, dead) := liveFlush aux.live aux.liveIndex aux.dead step.pos
    go m { retained with live, liveIndex, dead
                         liveSuccs := retained.liveSuccs.shrink step.pos
                         liveOpts := retained.liveOpts.shrink step.pos } rest
  | .close =>
    let (aux', found) := streettPopF cs cr aux step
    if found then some (some (step.state, ((frame :: rest).map (·.val.state)).reverse), aux', m)
    else go m aux' rest

theorem dfs_resume (top : aux.dstack.back? = some (low, mask)) :
    dfsGoM (streettOpsP cs cr) succs edgeMarks expand m aux (frame :: rest) =
    resume cs cr aux frame low mask succs edgeMarks expand m rest
      (select cs cr aux frame low mask) := by
  rcases frame with ⟨step, hs⟩
  rw [dfsGoM.eq_def]
  by_cases idx : step.idx < step.succ.size
  · simp only [select, status, idx, dite_true]
    cases live : (streettOpsP cs cr).getStatus aux step.succ[step.idx] with
    | dead => rfl
    | unknown => rfl
    | live pos =>
      simp only [resume, streettOpsP, streettUpdateP, top, Bool.false_eq_true, ite_false]
  · simp only [select, idx, dite_false]
    by_cases nonroot : low ≠ step.pos
    · simp only [ite_eq_left nonroot, resume, streettOpsP, streettPopF, top, nonroot, ite_false]
      cases aux.dstack.pop.back? <;> rfl
    have root := Classical.not_not.mp nonroot
    simp only [ite_eq_right nonroot]
    by_cases missing : mask ≠ fullAccMask cs.numMarks
    · simp only [ite_eq_left missing, resume, streettOpsP, streettPopF, top, root, ite_true,
        bne_iff_ne]
    simp only [ite_eq_right missing, resume, streettOpsP]
    cases streettPopF cs cr aux step with
    | mk a b => cases b <;> rfl

private theorem eq_word {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem live_tag (p : Nat) (hp : p < 2^63) :
    BitVec.ofNat 64 (p + 1) ≠ 0 ∧ BitVec.ofNat 64 (p + 1) + 1 ≠ 0 := by
  have one : BitVec.ofNat 64 (p + 1) + 1 = BitVec.ofNat 64 (p + 2) := by
    change (BitVec.ofNat 64 (p + 1) + BitVec.ofNat 64 1) = _
    rw [← BitVec.ofNat_add]
  rw [one]
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt (show p + 1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show p + 2 < 2^64 by omega)]

variable (cursor edges ptr : W)

theorem selected (bound : frame.val.idx ≤ frame.val.succ.size)
    (size : frame.val.succ.size < 2^60)
    (hl : low < 2^64) (hp : frame.val.pos < 2^64)
    (hm : mask < 2^64) (hn : cs.numMarks < 64)
    (live : ∀ p, status cs cr aux frame = .live p → p < 2^63) :
    let i := input cs cr aux frame low mask cursor edges ptr
    let a := select cs cr aux frame low mask
    i.action = a.code ∧ i.raw = a.raw ∧
    i.next.toNat = if frame.val.idx < frame.val.succ.size then frame.val.idx + 1 else frame.val.idx := by
  have hidx : frame.val.idx < 2^64 := by omega
  have hsize : frame.val.succ.size < 2^64 := by omega
  have hfull : fullAccMask cs.numMarks < 2^64 := by
    rw [fullAccMask, Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show cs.numMarks + 1 ≤ 64 by omega)
    omega
  simp only [input, Input.action, Input.raw, Input.next, select, eq_word hidx hsize,
    Ne, eq_word hl hp, eq_word hm hfull]
  by_cases idx : frame.val.idx < frame.val.succ.size
  · have ne := Nat.ne_of_lt idx
    have advance : (BitVec.ofNat 64 frame.val.idx + 1).toNat = frame.val.idx + 1 := by
      change (BitVec.ofNat 64 frame.val.idx + BitVec.ofNat 64 1).toNat = _
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [ne, idx, ite_false, ite_true, dite_true, advance]
    obtain ⟨s, hs⟩ : ∃ s, status cs cr aux frame = s := ⟨_, rfl⟩
    cases s with
    | dead => simp only [hs, tag, Action.code, Action.raw]; decide
    | unknown => simp [hs, tag, Action.code, Action.raw]
    | live p =>
      obtain ⟨nz, nd⟩ := live_tag p (live p hs)
      simp only [hs, tag, nz, nd, ite_false, Action.code, Action.raw, and_self]
  · have eq : frame.val.idx = frame.val.succ.size := by omega
    simp only [eq, ite_true, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
    split <;> simp [Action.code, Action.raw]
    split <;> exact ⟨rfl, rfl⟩

universe u w x

/-- Dispatch on any nonempty DFS stack agrees with the interned driver.
The assembly advances the cursor, selects a continuation and returns the
raw target tag. The continuation preserves the entire result, including
the witness and the threaded table. -/
def Correct (returns : Routine) : Prop :=
  ∀ {State : Type u} {L : Type w} {μ : Type x}
    [BEq State] [Hashable State] [Inhabited State] [LawfulBEq State] [LawfulHashable State]
    (cs : CompiledSpec State L) (cr : Nat)
    (succs : State → Array State) (edgeMarks : State → State → Std.HashSet Nat)
    (expand : μ → State → Expansion State × μ) (m : μ)
    (aux : StreettAuxF State) (frame : Frame State Nat) (rest : List (Frame State Nat))
    (low mask : Nat) (cursor edges ptr : W),
    aux.dstack.back? = some (low, mask) →
    frame.val.idx ≤ frame.val.succ.size → frame.val.succ.size < 2^60 →
    low < 2^64 → frame.val.pos < 2^64 → mask < 2^64 → cs.numMarks < 64 →
    (∀ p, status cs cr aux frame = .live p → p < 2^63) →
    let i := input cs cr aux frame low mask cursor edges ptr
    let a := select cs cr aux frame low mask
    returns i a.code a.raw ∧
    i.next.toNat = (if frame.val.idx < frame.val.succ.size then frame.val.idx + 1 else frame.val.idx) ∧
    dfsGoM (streettOpsP cs cr) succs edgeMarks expand m aux (frame :: rest) =
      resume cs cr aux frame low mask succs edgeMarks expand m rest a

theorem dispatch_correct {returns : Routine} (h : Computes returns) : Correct returns := by
  intro State L μ _ _ _ _ _ cs cr succs edgeMarks expand m aux frame rest
    low mask cursor edges ptr top bound size hl hp hm hn live
  obtain ⟨code, raw, next⟩ := selected cs cr aux frame low mask cursor edges ptr
    bound size hl hp hm hn live
  have call := h (input cs cr aux frame low mask cursor edges ptr)
  rw [code, raw] at call
  exact ⟨call, next, dfs_resume cs cr aux frame low mask succs edgeMarks expand m rest top⟩

end GenericLasso.Interned.Dispatch
