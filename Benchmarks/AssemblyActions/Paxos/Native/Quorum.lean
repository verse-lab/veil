module

public import Tally
public import PaxosRows

@[expose] public section

namespace PaxosNative
open Veil Paxos PaxosResponder
open PaxosPropose (replies scan prior same)
open GenericLace.Native (W)

-- TSet has no filter law. This holds definitionally for the concrete message
-- storage used in the example, at all parameter sizes.
def FiltersInOrder (M L : Type) [TSet M L] : Prop :=
  ∀ (l : L) (p : M → Bool), TSet.toList (TSet.filter l p) = (TSet.toList l).filter p

theorem ordList_filter (M : Type) [Ord M] [Std.TransOrd M] [Std.LawfulEqOrd M] [DecidableEq M] :
    FiltersInOrder M (OrdList M) := fun _ _ => rfl

variable {A V Q : Type} {n : Nat} {L C : Type}
local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n
local notation "S" => Paxos.State (FieldConcreteType A V Q n L C)

theorem Codec.acc_eq (k : Codec A V) (x y : A) : k.acc x = k.acc y ↔ x = y := by
  constructor
  · intro h
    simpa only [k.acc_inv] using congrArg k.unpackAcc h
  · exact congrArg k.acc

theorem Codec.val_eq (k : Codec A V) (x y : Option V) : k.val x = k.val y ↔ x = y := by
  constructor
  · intro h
    simpa only [k.val_inv] using congrArg k.unpackVal h
  · exact congrArg k.val

theorem ballot_nat (bound : n + 2 ≤ 2^63) (b : B) : (ballot b).toNat = b.val := by
  rw [ballot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem ballot_lt (bound : n + 2 ≤ 2^63) (b d : B) : ballot b < ballot d ↔ b < d := by
  rw [BitVec.lt_def, ballot_nat bound, ballot_nat bound]
  rfl

theorem scan_le [DecidableEq V] (v : V) (xs : List M) (h : W) (bound : n + 2 ≤ 2^63) :
    ballot (scan v xs).greatest ≤ h ↔ ∀ m ∈ xs, ballot (prior m) ≤ h := by
  simp only [BitVec.le_def, ballot_nat bound]
  induction xs with
  | nil => simp [PaxosPropose.scan]
  | cons m xs ih =>
    rw [show scan v (m :: xs) = PaxosPropose.includeReply v m (scan v xs) from rfl]
    simp only [PaxosPropose.includeReply, Fin.val_max, Nat.max_le, ih, List.forall_mem_cons]

variable [Ord A] [TSet (PaxosMsg A V n) L] [Membership A Q]
  [TSet A C] [Enumeration A] [∀ (a : A) (q : Q), Decidable (a ∈ q)]

def query (k : Codec A V) (s : S) (b : B) (v : V) (q : Q) (c : C) : Query :=
  ⟨messages k s,
    (Enumeration.allValues : List A).map (fun a =>
      ⟨k.acc a, TSet.contains a c, decide (a ∈ q)⟩),
    ballot b, k.val (some v)⟩

theorem query_fits (k : Codec A V) (s : S) (b : B) (v : V) (q : Q) (c : C)
    (bound : n + 2 ≤ 2^63) (span : (messages k s).length * 40 < 2 ^ 64)
    (short : (Enumeration.allValues : List A).length < 2 ^ 64) :
    (query k s b v q c).Fits := by
  refine ⟨by simpa [query] using short, span, ballot_fits bound _, ?_⟩
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  cases m <;> first | apply ballot_fits bound | change 0 < 2 ^ 63; decide

omit [Membership A Q] [Enumeration A] [∀ (a : A) (q : Q), Decidable (a ∈ q)] in
theorem replies_mem (s : S) (b : B) (c : C) (m : M) (law : FiltersInOrder M L) :
    m ∈ TSet.toList (replies b c s) ↔
      m ∈ TSet.toList (s.msgs : L) ∧ ∃ a p w, m = .phase1b a b p w ∧ TSet.contains a c = true := by
  rw [replies, law, law, List.mem_filter, List.mem_filter]
  cases m <;> simp [and_assoc]

omit [Membership A Q] [Enumeration A] [∀ (a : A) (q : Q), Decidable (a ∈ q)] in
theorem reports_iff (k : Codec A V) (s : S) (b : B) (c : C) (a : A) (m : M)
    (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) :
    TSet.contains a c = true ∧ m ∈ TSet.toList (s.msgs : L) ∧
      reports (ballot b) (k.acc a) (encode k m) = true ↔
    m ∈ TSet.toList (replies b c s) ∧ ∃ p w, m = .phase1b a b p w := by
  rw [replies_mem _ _ _ _ law]
  cases m <;> simp [reports, encode, ballot_eq bound, k.acc_eq]
  grind

theorem limits_iff [DecidableEq V] (k : Codec A V) (s : S) (b : B) (v : V) (q : Q) (c : C)
    (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) (h g : W) :
    let u := query k s b v q c
    within (total u u.members ⟨0, 0⟩) h g ↔
      ∀ m ∈ TSet.toList (replies b c s), ballot (prior m) ≤ h ∧
        (same v m = true → ballot (prior m) ≤ g) := by
  dsimp only
  rw [total_limits, and_iff_right (show within ⟨0, 0⟩ h g from ⟨Nat.zero_le _, Nat.zero_le _⟩)]
  simp only [query, messages, List.forall_mem_map, Enumeration.complete, forall_const]
  constructor
  · intro limits m hm
    obtain ⟨_, a, p, w, rfl, _⟩ := (replies_mem s b c m law).mp hm
    obtain ⟨sel, mem, rep⟩ := (reports_iff k s b c a _ bound law).mpr ⟨hm, _, _, rfl⟩
    simpa only [limit, encode, prior, k.val_eq, same, decide_eq_true_eq] using limits a sel _ mem rep
  · intro limits a sel m mem report
    obtain ⟨hm, p, w, rfl⟩ := (reports_iff k s b c a _ bound law).mp ⟨sel, mem, report⟩
    simpa only [limit, encode, prior, k.val_eq, same, decide_eq_true_eq] using limits _ hm

theorem coverage_iff [DecidableEq A] (k : Codec A V) (s : S) (b : B) (v : V) (q : Q) (c : C)
    (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) :
    let u := query k s b v q c
    covers u u.members ↔ PaxosPropose.covers q (TSet.toList (replies b c s)) = true := by
  simp only [query, covers, messages, List.forall_mem_map, Enumeration.complete,
    forall_const, PaxosPropose.covers, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · intro h a
    by_cases ha : a ∈ q
    · obtain ⟨sel, x, hx, report⟩ := h a ha
      obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hm, p, w, rfl⟩ := (reports_iff k s b c a m bound law).mp ⟨sel, mem, report⟩
      exact .inr ⟨_, hm, by simp⟩
    · exact .inl ha
  · intro h a ha
    obtain ⟨m, hm, eq⟩ := (h a).resolve_left (fun e => e ha)
    obtain ⟨_, a', p, w, rfl, _⟩ := (replies_mem s b c m law).mp hm
    simp at eq
    subst a'
    obtain ⟨sel, mem, report⟩ := (reports_iff k s b c a _ bound law).mpr ⟨hm, _, _, rfl⟩
    exact ⟨sel, _, List.mem_map.mpr ⟨_, mem, rfl⟩, report⟩

variable [DecidableEq V]

theorem maxima (k : Codec A V) (s : S) (b : B) (v : V) (q : Q) (c : C)
    (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) :
    let u := query k s b v q c
    let r := total u u.members ⟨0, 0⟩
    let t := scan v (TSet.toList (replies b c s))
    r.high = ballot t.greatest ∧
      (r.high ≠ 0 → (r.high = r.matched ↔ t.matched = true)) := by
  let u := query k s b v q c
  let r := total u u.members ⟨0, 0⟩
  let xs := TSet.toList (replies b c s)
  let t := scan v xs
  have limits (h g : W) : within r h g ↔
      ∀ m ∈ xs, ballot (prior m) ≤ h ∧ (same v m = true → ballot (prior m) ≤ g) :=
    limits_iff k s b v q c bound law h g
  have upper := (limits r.high r.matched).mp ⟨BitVec.le_refl _, BitVec.le_refl _⟩
  have lt : ballot t.greatest ≤ r.high :=
    (scan_le v xs _ bound).mpr (fun m hm => (upper m hm).1)
  have dominates := (scan_le v xs _ bound).mp (BitVec.le_refl _)
  have ge := (limits (ballot t.greatest) (ballot t.greatest)).mpr
    (fun m hm => ⟨dominates m hm, fun _ => dominates m hm⟩)
  have eq := BitVec.le_antisymm ge.1 lt
  refine ⟨eq, ?_⟩
  intro nz
  rw [PaxosPropose.scan_match]
  constructor
  · intro tie
    by_contra absent
    have nonzero : r.high.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
    let cutoff := BitVec.ofNat 64 (r.high.toNat - 1)
    have hc : cutoff.toNat = r.high.toNat - 1 := by
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.high.isLt)
    have low := (limits r.high cutoff).mpr (by
      intro m hm
      refine ⟨(upper m hm).1, ?_⟩
      intro sameVal
      have ne : ballot (prior m) ≠ r.high := by
        intro he
        exact absent ⟨m, hm, (ballot_eq bound _ _).mp (he.trans eq), sameVal⟩
      have e : (ballot (prior m)).toNat ≠ r.high.toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
      have le := BitVec.le_def.mp (upper m hm).1
      rw [BitVec.le_def, hc]
      omega)
    have impossible := BitVec.le_def.mp low.2
    change r.high = r.matched at tie
    rw [← tie, hc] at impossible
    omega
  · rintro ⟨m, hm, hit, sameVal⟩
    have lo := (upper m hm).2 sameVal
    change prior m = t.greatest at hit
    rw [hit, ← eq] at lo
    exact BitVec.le_antisymm lo (Std.le_trans ge.2 lt)

theorem allowed_spec [DecidableEq A] (k : Codec A V) (s : S) (b : B) (v : V) (q : Q) (c : C)
    (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) :
    allowed (query k s b v q c) = 1 ↔
      PaxosPropose.allowed q b v (TSet.toList (replies b c s)) = 1 := by
  let u := query k s b v q c
  let r := total u u.members ⟨0, 0⟩
  let xs := TSet.toList (replies b c s)
  let t := scan v xs
  have valid : t.valid = true := by
    apply (PaxosPropose.scan_valid v xs).mpr
    intro m hm
    obtain ⟨_, a, p, w, rfl, _⟩ := (replies_mem _ _ _ _ law).mp hm
    rfl
  change tally u u.members ⟨0, 0⟩ = 1 ↔ _
  have coverage : covers u u.members ↔ PaxosPropose.covers q xs = true :=
    coverage_iff k s b v q c bound law
  rw [tally_one, coverage, permits_one]
  obtain ⟨eq, matched⟩ := maxima k s b v q c bound law
  change r.high = ballot t.greatest at eq
  change r.high ≠ 0 → (r.high = r.matched ↔ t.matched = true) at matched
  have flag (x : Bool) : PaxosPropose.flag x ≠ 0 ↔ x = true := by cases x <;> decide
  change PaxosPropose.covers q xs = true ∧ (r.high = 0 ∨ r.high = r.matched ∧ r.high < ballot b) ↔
    PaxosPropose.accept (PaxosPropose.flag (t.valid && PaxosPropose.covers q xs))
      (ballot t.greatest) (PaxosPropose.flag t.matched) (ballot b) = 1
  rw [← eq, PaxosPropose.accept]
  simp only [flag, valid, Bool.true_and]
  split <;> grind

variable [DecidableEq A] [Inhabited A] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [Std.TransOrd A] [Std.LawfulEqOrd A] [Display V] [Enumeration V] [Display Q] [Enumeration Q]
  [Display L] [Display C] [Enumeration C]

def proposals (k : Codec A V) (s : S) (b : B) : List Row :=
  (Enumeration.allValues : List V).flatMap fun v =>
    (Enumeration.allValues : List Q).flatMap fun q =>
      (Enumeration.allValues : List C).flatMap fun c =>
        if allowed (query k s b v q c) = 1 then
          request 2 (ballot b) (k.val (some v)) (messages k s)
        else []

theorem proposals_eq (k : Codec A V) (s : S) (b : B) (bound : n + 2 ≤ 2 ^ 63)
    (law : FiltersInOrder M L) :
    PaxosPropose.run2a b s = decode k s (proposals k s b) := by
  rw [PaxosPropose.proposals_correct b s (by omega), PaxosPropose.proposals, proposals, decode]
  split
  · rename_i fresh
    simp only [List.map_flatMap, allowed_spec k s b _ _ _ bound law]
    congr 1
    funext v
    congr 1
    funext q
    congr 1
    funext c
    split
    · rw [request, ite_eq_right (by
        rw [ballot_zero bound, has_proposal k s b bound]
        exact not_or.mpr fresh)]
      simp [successor, k.val_inv, unpack_ballot bound]
    · rfl
  · rename_i blocked
    have disabled : ballot b = 0 ∨ existsRequest 2 (ballot b) (messages k s) = true := by
      rw [ballot_zero bound, has_proposal k s b bound]
      grind
    simp only [request, ite_eq_left disabled]
    simp

variable [Repr A] [Repr V]
local notation "R" => Theory A V Q n L C
local notation "K" => Label A V Q n L C

def execute (k : Codec A V) (label : K) (_ : R) (s : S) :
    TsilT (PeDivM (List Choice)) (Except Int Unit × S) :=
  decode k s (match label with
    | .Phase1a b => request 1 (ballot b) 0 (messages k s)
    | .Phase1b a => responses 1 (acceptor k s a) (messages k s)
    | .Phase2a b => proposals k s b
    | .Phase2b a => responses 2 (acceptor k s a) (messages k s))

theorem actions_eq (k : Codec A V) (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) :
    letI : LogSwitch := ⟨false⟩
    Paxos.NextAct.extracted R S A V Q n L C = execute k := by
  letI : LogSwitch := ⟨false⟩
  funext label environment s
  cases environment
  cases label with
  | Phase1a b => exact prepares k s b bound
  | Phase1b a => exact promises k s a bound
  | Phase2a b => exact proposals_eq k s b bound law
  | Phase2b a => exact votes k s a bound

theorem transitions_eq (k : Codec A V) (s : S) (bound : n + 2 ≤ 2 ^ 63) (law : FiltersInOrder M L) :
    letI : LogSwitch := ⟨false⟩
    (Paxos.enumerableTransitionSystem A V Q n L C {}).tr {} s =
      Extract.transitionsOfLabelsRev (execute k) (fun l _ => l) {} s
        (Enumeration.allValues : List K).reverse ⟨[], []⟩ := by
  letI : LogSwitch := ⟨false⟩
  rw [← actions_eq (Q := Q) (C := C) k bound law]
  rfl

end PaxosNative
