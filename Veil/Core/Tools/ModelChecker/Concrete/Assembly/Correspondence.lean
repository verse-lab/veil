module

public import History
public import Refine
public import Protocol
import all Veil.Core.Tools.ModelChecker.Concrete.Sequential

/-!
While the FIFO is running, each pending item has the same discovery
history in the native marker array and in Lace's log. Inserting a fresh
entry cannot change any earlier path. Only the current queue and the
parent being expanded need these witnesses.
-/

@[expose] public section

namespace GenericLace.Native
open Veil Veil.ModelChecker Veil.ModelChecker.Concrete LaceSpec

variable {ρ σ κ : Type}

theorem History.reachable {m : Model ρ σ κ} {pack : σ → W} {n : Nat}
    {look : LogLookup Nat κ} {marks : Marks} {s : σ}
    (h : History m pack n look marks s) : (system m).reachable s := by
  induction h with
  | init _ _ state => exact .init _ (List.mem_of_getElem? state)
  | step _ _ _ _ success _ _ ih => exact .step _ _ ih ⟨_, List.mem_of_getElem? success⟩

namespace Discovery

structure Setup (ρ σ κ : Type) where
  m : Model ρ σ κ
  pack : σ → W
  keys : List W
  rows : Rows
  roots : List σ
  valid : Valid keys rows
  member : roots.map pack ⊆ keys
  small : (roots.map pack).length < 2^24
  impl : ImplementsRows m pack rows roots

variable (p : Setup ρ σ κ)

abbrev Ctx := @SequentialSearchContext σ κ Nat p.m.table p.m.fingerprint p.m.labels
abbrev Log := @Std.HashMap Nat (LogEntry Nat κ) p.m.fingerprint.toBEq p.m.fingerprint.toHashable
abbrev lookup (log : Log p) := @logLookup κ Nat p.m.fingerprint.toBEq p.m.fingerprint.toHashable log
abbrev Path (log : Log p) (marks : Marks) :=
  History p.m p.pack p.roots.length (lookup p log) marks

private theorem extend {log : Log p} {marks : Marks} {s t : σ}
    (path : Path p log marks t) (hs : (system p.m).reachable s)
    (fresh : lookup p log (p.m.fingerprint.view s) = none)
    (e : LogEntry Nat κ) (w : W) :
    letI := p.m.fingerprint
    Path p (log.insert (p.m.fingerprint.view s) e) (put marks (p.pack s) w) t := by
  letI := p.m.fingerprint
  have keep : ∀ t, (system p.m).reachable t → ∀ entry,
      lookup p log (p.m.fingerprint.view t) = some entry →
      lookup p (log.insert (p.m.fingerprint.view s) e) (p.m.fingerprint.view t) = some entry ∧
        put marks (p.pack s) w (p.pack t) = marks (p.pack t) := by
    intro t ht entry old
    have ne : p.m.fingerprint.view t ≠ p.m.fingerprint.view s := by
      intro eq
      rw [eq, fresh] at old
      contradiction
    have diff := mt (p.impl.keys t s ht hs).mp ne
    refine ⟨?_, ite_eq_right diff⟩
    have ins := @logLookup_insert κ Nat p.m.fingerprint.toBEq p.m.fingerprint.toHashable _ _ log (p.m.fingerprint.view s) e
    unfold lookup
    rw [ins]
    simpa only [lookUpdate, beq_iff_eq, ite_eq_right (Ne.symm ne)] using old
  induction path with
  | init i small state entry word =>
    obtain ⟨a,b⟩ := keep _ (.init _ (List.mem_of_getElem? state)) _ entry
    exact .init i small state a (b.trans word)
  | step prev nz bound small success entry word ih =>
    obtain ⟨a,b⟩ := keep _ (.step _ _ prev.reachable ⟨_, List.mem_of_getElem? success⟩) _ entry
    exact .step ih nz bound small success a (b.trans word)

private structure Pending (log : Log p) (marks : Marks) (item : QueueItem Nat σ) : Prop where
  key : item.fingerprint = p.m.fingerprint.view item.state
  member : p.pack item.state ∈ p.keys
  path : Path p log marks item.state

private def Sync (c : Ctx p) (f : Fifo) (marks : Marks) : Prop :=
  letI := p.m.fingerprint
  letI := p.m.labels
  c.base.finished = none ∧
  f.queue = (c.queue.toList.map fun x => p.pack x.state) ∧
  (∀ x ∈ c.queue.toList, Pending p c.log marks x) ∧
  (∀ s, (system p.m).reachable s → (p.pack s ∈ f.seen ↔ p.m.fingerprint.view s ∈ c.log))

private theorem seed_all (roots : List σ) (i : Nat)
    (length : i + roots.length = p.roots.length)
    (indices : ∀ j, j < roots.length → (system p.m).initStates[i+j]? = roots[j]?)
    (member : roots.map p.pack ⊆ p.keys)
    (reps : List (QueueItem Nat σ)) (log : Log p) (f : Fifo) (marks : Marks)
    (queue : f.queue = reps.map fun x => p.pack x.state)
    (pending : ∀ x ∈ reps, Pending p log marks x)
    (seen : letI := p.m.fingerprint
            ∀ s, (system p.m).reachable s → (p.pack s ∈ f.seen ↔ p.m.fingerprint.view s ∈ log)) :
    letI := p.m.fingerprint
    letI := p.m.labels
    let acc := roots.foldlIdx initialLogAndRepresentativesCoreSequential (reps, log) i
    Sync p ⟨BaseSearchContext.initial p.roots.length, LabelTable.replicate κ default, acc.2,
      fQueue.ofList acc.1⟩ ((roots.map p.pack).foldl Fifo.seed f) (seedLog (roots.map p.pack) f marks) := by
  letI := p.m.fingerprint
  letI := p.m.labels
  induction roots generalizing i reps log f marks with
  | nil =>
    refine ⟨rfl, ?_, ?_, seen⟩
    · simpa [fQueue.ofList, fQueue.toList] using queue
    · simpa [fQueue.ofList, fQueue.toList, seedLog] using pending
  | cons s roots ih =>
    have state : (system p.m).initStates[i]? = some s := by simpa using indices 0 (by simp)
    have hs : (system p.m).reachable s := .init _ (List.mem_of_getElem? state)
    have rest : ∀ j, j < roots.length → (system p.m).initStates[i+1+j]? = roots[j]? := by
      intro j hj
      rw [show i+1+j = i+(j+1) by omega, indices _ (by simp [hj])]
      rfl
    simp only [List.map_cons, List.cons_subset] at member
    simp only [List.length_cons] at length
    specialize ih (i+1) (by omega) rest member.2
    simp only [List.foldlIdx_cons, initialLogAndRepresentativesCoreSequential,
      List.map_cons, List.foldl_cons, seedLog, Fifo.seed, Std.HashMap.contains_iff_mem]
    by_cases old : p.pack s ∈ f.seen
    · have mem := (seen s hs).mp old
      simp only [old, mem, ite_true]
      exact ih reps log f marks queue pending seen
    · have mem := mt (seen s hs).mpr old
      simp only [old, mem, ite_false]
      apply ih
      · simp [queue]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨rfl, member.1, .init (i := i) (by omega) ?_ state ?_ ?_⟩
          · simpa using p.small
          · simp [lookup, logLookup]
          · simp [put, show p.roots.length - i = roots.length + 1 by omega]
        · obtain ⟨k, h, path⟩ := pending x hx
          exact ⟨k, h, extend p path hs (Std.HashMap.getElem?_eq_none mem) _ _⟩
      · intro t ht
        simp only [List.mem_cons, seen t ht, p.impl.keys t s ht hs, Std.HashMap.mem_insert]
        simp
        exact or_congr eq_comm Iff.rfl

private theorem initial :
    letI := p.m.fingerprint
    letI := p.m.labels
    Sync p (Engine.start (T := p.m.table) (κ := κ) p.roots) (start (p.roots.map p.pack))
      (seedLog (p.roots.map p.pack) ⟨[], []⟩ blank) := by
  letI := p.m.fingerprint
  letI := p.m.labels
  have roots : (system p.m).initStates = p.roots := congrArg Initial.states p.impl.initial
  simp only [Engine.start, initialLogAndRepresentativesSequential,
    Veil.List.foldlIdxWithLengthReturned_eq_foldlIdx, start, Nat.zero_add]
  exact seed_all p p.roots 0 (by simp) (by simp [roots]) p.member [] ∅ ⟨[], []⟩ blank
    rfl (by simp) (by simp)

private theorem children {s : σ} (hk : p.pack s ∈ p.keys)
    (depth idx : Nat) (xs : List (κ × σ)) (size : idx + xs.length < 2^24)
    (member : (xs.map fun e => p.pack e.2) ⊆ p.keys)
    (indices : ∀ j, j < xs.length →
      ((system p.m).tr p.m.theoryValue s).successes[idx+j]? = xs[j]?)
    {c : Ctx p} {f : Fifo} {marks : Marks}
    (sync : Sync p c f marks)
    (parent : letI := p.m.fingerprint; letI := p.m.labels; Path p c.log marks s) :
    letI := p.m.fingerprint
    letI := p.m.labels
    let ks := xs.map fun e => p.pack e.2
    Sync p (c.processSuccessors (p.m.fingerprint.view s) depth idx xs) (ks.foldl Fifo.add f)
      (rowLog (p.pack s) ks idx f marks) := by
  letI := p.m.fingerprint
  letI := p.m.labels
  induction xs generalizing c f marks idx with
  | nil => exact sync
  | cons x xs ih =>
    obtain ⟨l,t⟩ := x
    have step : ((system p.m).tr p.m.theoryValue s).successes[idx]? = some (l,t) := by
      simpa using indices 0 (by simp)
    have ht : (system p.m).reachable t :=
      .step _ _ parent.reachable ⟨_, List.mem_of_getElem? step⟩
    have rest : ∀ j, j < xs.length →
        ((system p.m).tr p.m.theoryValue s).successes[idx+1+j]? = xs[j]? := by
      intro j hj
      rw [show idx+1+j = idx+(j+1) by omega, indices _ (by simp [hj])]
      rfl
    simp only [List.map_cons, List.cons_subset] at member
    simp only [List.length_cons] at size
    obtain ⟨running, queue, pending, seen⟩ := sync
    simp only [SequentialSearchContext.processSuccessors, List.foldlIdx_cons,
      SequentialSearchContext.tryExploreNeighbor, Std.HashMap.contains_iff_mem,
      List.map_cons, List.foldl_cons, rowLog, Fifo.add]
    by_cases old : p.pack t ∈ f.seen
    · have mem := (seen _ ht).mp old
      simp only [mem, old, ite_true]
      exact ih (idx+1) (by omega) member.2 rest ⟨running, queue, pending, seen⟩ parent
    · have mem := mt (seen _ ht).mpr old
      have fresh : lookup p c.log (p.m.fingerprint.view t) = none := Std.HashMap.getElem?_eq_none mem
      simp only [mem, old, ite_false]
      apply ih (idx+1) (by omega) member.2 rest
      · refine ⟨running, ?_, ?_, ?_⟩
        · simp [queue]
        · simp
          rintro x (hx | rfl)
          · obtain ⟨key, h, path⟩ := pending x hx
            exact ⟨key, h, extend p path ht fresh _ _⟩
          · refine ⟨rfl, member.1, .step (extend p parent ht fresh _ _)
              (p.valid.codes _ hk).1 (p.valid.bounds _ hk) (by omega) step ?_ ?_⟩
            · simp [lookup, logLookup]
            · simp [put]
        · intro u hu
          simp only [List.mem_cons, seen u hu, p.impl.keys u t hu ht, Std.HashMap.mem_insert]
          simp
          exact or_congr eq_comm Iff.rfl
      · exact extend p parent ht fresh _ _

inductive Stopped (x : Nat) : ViolationKind → Option (TerminationReason Nat) → Prop where
  | safety (names) : Stopped x (.safetyFailure names) (some (.earlyTermination (.foundViolatingState x names)))
  | deadlock : Stopped x .deadlock (some (.earlyTermination (.deadlockOccurred x)))
  | assertion (e) : Stopped x (.assertionFailure e) (some (.earlyTermination (.assertionFailed x e)))

private theorem assessed (pack : σ → W) (r : Row σ κ) (key depth : Nat) :
    match (Engine.assess failFast key depth r).2 with
    | some reason => rowKeys pack r = none ∧ Stopped key (issue r) (some (.earlyTermination reason))
    | none => rowKeys pack r = some (r.successes.map fun e => pack e.2) := by
  rcases r with ⟨(_|_), t, s, (_|_)⟩ <;> cases t <;> cases s <;>
    first | rfl | exact ⟨rfl, .safety _⟩ | exact ⟨rfl, .assertion _⟩ | exact ⟨rfl, .deadlock⟩

private theorem repeat_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n + 1) x = Nat.repeat f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

private theorem stopped (c : Ctx p) (done : letI := p.m.fingerprint; letI := p.m.labels
    c.base.finished.isSome) (n : Nat) :
    letI := p.m.fingerprint
    letI := p.m.labels
    Nat.repeat (Engine.step failFast (reference p.m).expand) n c = c := by
  letI := p.m.fingerprint
  letI := p.m.labels
  induction n with
  | zero => rfl
  | succ n ih =>
    change Engine.step _ _ (Nat.repeat _ n c) = c
    rw [ih, Engine.step, ite_eq_left (show c.base.hasFinished = true from done)]

def Failure (out : Output) (c : Ctx p) : Prop :=
  letI := p.m.fingerprint
  letI := p.m.labels
  out.code = 1 → ∃ s, out.bad = p.pack s ∧ Path p c.log out.marks s ∧
    Stopped (p.m.fingerprint.view s) (issue ((reference p.m).expand s)) c.base.finished

private theorem run (fuel : Nat) {c : Ctx p} {f : Fifo} {marks : Marks}
    (sync : Sync p c f marks) :
    letI := p.m.fingerprint
    letI := p.m.labels
    Failure p (runLog p.rows fuel f marks)
      (Nat.repeat (Engine.step failFast (reference p.m).expand) fuel c) := by
  letI := p.m.fingerprint
  letI := p.m.labels
  induction fuel generalizing c f marks with
  | zero => simp [Failure, runLog]
  | succ n ih =>
    rw [repeat_succ]
    have dq := fQueue.dequeue?_spec c.queue
    obtain ⟨running, queue, pending, seenEq⟩ := sync
    rcases f with ⟨seen, q⟩
    dsimp only at queue
    subst q
    have notdone : c.base.hasFinished = false := by simp [BaseSearchContext.hasFinished, running]
    cases hd : c.queue.dequeue? with
    | none =>
      rw [hd] at dq
      dsimp only at dq
      simp [Failure, dq, runLog]
    | some item =>
      obtain ⟨⟨key, s, depth⟩, tail⟩ := item
      rw [hd] at dq
      dsimp only at dq
      rw [dq] at pending
      obtain ⟨⟨eq, member, path⟩, ht⟩ := List.forall_mem_cons.mp pending
      dsimp only at eq member path
      subst key
      have expand := p.impl.expand s path.reachable
      simp only [Engine.step, notdone, Bool.false_eq_true, ite_false, hd, dq, List.map_cons,
        runLog, expand]
      have row := assessed p.pack ((reference p.m).expand s) (p.m.fingerprint.view s)
        c.base.completedDepth
      generalize Engine.assess failFast (p.m.fingerprint.view s) c.base.completedDepth
        ((reference p.m).expand s) = result at row ⊢
      rcases result with ⟨problems, _ | reason⟩
      · dsimp only at row ⊢
        have bounds := p.valid.closed _ member _ (expand.trans row)
        rw [row]
        dsimp only
        apply ih
        apply children p member _ 0 _ (by simpa using bounds.2) bounds.1
        · intro j _
          simp [reference]
        · exact ⟨running, rfl, ht, seenEq⟩
        · exact path
      · dsimp only at row ⊢
        rw [row.1, stopped p _ (by rfl)]
        exact fun _ => ⟨s, rfl, path, row.2⟩

theorem failure (fuel : Nat) :
    letI := p.m.fingerprint
    letI := p.m.labels
    Failure p (logged p.rows fuel (p.roots.map p.pack))
      (Engine.run (T := p.m.table) p.m.params.earlyTerminationConditions (reference p.m) fuel) := by
  letI := p.m.fingerprint
  letI := p.m.labels
  simp only [Engine.run, p.impl.policy, p.impl.initial, logged]
  exact run p fuel (initial p)

end Discovery
end GenericLace.Native
