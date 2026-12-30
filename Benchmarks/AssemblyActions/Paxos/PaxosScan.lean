module

public import PaxosProposeSpec
public import PaxosPropose

@[expose] public section
namespace PaxosPropose
open Veil Paxos

variable {A V : Type} {n : Nat}
local notation "B" => BallotTy n
local notation "M" => PaxosMsg A V n

def response : M → Bool
  | .phase1b .. => true
  | _ => false

def prior : M → B
  | .phase1b _ _ b _ => b
  | _ => 0

def same [DecidableEq V] (v : V) : M → Bool
  | .phase1b _ _ _ old => decide (old = some v)
  | _ => false

structure Summary (n : Nat) where
  valid : Bool
  greatest : BallotTy n
  matched : Bool

variable [DecidableEq V]

def includeReply (v : V) (m : M) (r : Summary n) : Summary n :=
  let high := max (prior m) r.greatest
  ⟨response m && r.valid, high,
   ((prior m == high) && same v m) || ((r.greatest == high) && r.matched)⟩

def scan (v : V) (xs : List M) : Summary n :=
  xs.foldr (includeReply v) ⟨true, 0, false⟩

theorem scan_valid (v : V) (xs : List M) :
    (scan v xs).valid = true ↔ ∀ m ∈ xs, response m = true := by
  induction xs with
  | nil => simp [scan]
  | cons m xs ih =>
    rw [show scan v (m :: xs) = includeReply v m (scan v xs) from rfl]
    simp [includeReply, ih]

theorem scan_bound (v : V) (xs : List M) (b : B) :
    (scan v xs).greatest ≤ b ↔ ∀ m ∈ xs, prior m ≤ b := by
  induction xs with
  | nil => simp [scan]
  | cons m xs ih =>
    rw [show scan v (m :: xs) = includeReply v m (scan v xs) from rfl]
    simp [includeReply, Std.max_le_iff, ih]

theorem scan_match (v : V) (xs : List M) :
    (scan v xs).matched = true ↔ ∃ m ∈ xs, prior m = (scan v xs).greatest ∧ same v m = true := by
  induction xs with
  | nil => simp [scan]
  | cons m xs ih =>
    rw [show scan v (m :: xs) = includeReply v m (scan v xs) from rfl]
    simp only [includeReply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (⟨h,hv⟩ | ⟨h,w,hw,e,hv⟩)
      · exact ⟨m, List.mem_cons_self, h, hv⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, e.trans h, hv⟩
    · rintro ⟨w,hw,e,hv⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨e,hv⟩
      · have le := (scan_bound v xs _).mp (Fin.le_refl _) w hw
        have hi : (scan v xs).greatest = max (prior m) (scan v xs).greatest :=
          Fin.le_antisymm (Std.right_le_max ..) (e ▸ le)
        exact .inr ⟨hi,w,hw,e.trans hi.symm,hv⟩

variable {Q L C : Type} [Ord A] [TSet (PaxosMsg A V n) L]
  [DecidableEq A] [Inhabited A] [Inhabited V]
  [DecidableEq Q] [Inhabited Q] [Membership A Q]
  [DecidableEq L] [Inhabited L] [DecidableEq C] [Inhabited C]
  [TSet A C] [Enumeration A] [Std.TransOrd A] [Std.LawfulEqOrd A]

local notation "R" => Theory A V Q n L C
local notation "S" => State (FieldConcreteType A V Q n L C)

theorem no_vote (s : S) (v : V) (l : L) :
    allNoBallot l ({} : R) s ↔
    (scan v (TSet.toList l)).valid = true ∧ (scan v (TSet.toList l)).greatest = 0 := by
  cases s
  rw [scan_valid, Fin.le_antisymm_iff, scan_bound]
  constructor
  · intro h
    have H (m : M) (hm : m ∈ TSet.toList l) : response m = true ∧ prior m ≤ 0 := by
      have e := h ⟨m, (TSet.toList_contains_iff _ _).mpr hm⟩
      cases m <;> simp [response, prior] at e ⊢
      exact of_decide_eq_true e
    exact ⟨fun m hm => (H m hm).1, fun m hm => (H m hm).2, Nat.zero_le _⟩
  · rintro ⟨h, p, _⟩ ⟨m, hm⟩
    have mem := (TSet.toList_contains_iff _ _).mp hm
    have hv := h m mem
    have hp := p m mem
    cases m <;> simp [response, prior] at hv hp ⊢
    exact decide_eq_true hp

theorem has_vote (s : S) (b : B) (v : V) (l : L) :
    validBallotExists l b v ({} : R) s ↔
    let r := scan v (TSet.toList l)
    r.valid = true ∧ r.greatest < b ∧ r.greatest ≠ 0 ∧ r.matched = true := by
  cases s
  dsimp only
  rw [scan_valid, scan_match]
  have maxBound := (scan_bound v (TSet.toList l) _).mp (Fin.le_refl _)
  constructor
  · rintro ⟨c, lt, pos, all, ⟨m, hm⟩, e⟩
    have H (w : M) (hw : w ∈ TSet.toList l) : response w = true ∧ prior w ≤ c := by
      have ok := all ⟨w, (TSet.toList_contains_iff _ _).mpr hw⟩
      cases w <;> simp [response, prior] at ok ⊢
      exact ok
    have ok : prior m = c ∧ same v m = true := by
      cases m <;> simp [prior, same] at e ⊢
      exact e
    have mem := (TSet.toList_contains_iff _ _).mp hm
    have eq := Fin.le_antisymm ((scan_bound v (TSet.toList l) c).mpr (fun w hw => (H w hw).2))
      (show c ≤ _ from ok.1 ▸ maxBound m mem)
    rw [eq]
    exact ⟨fun w hw => (H w hw).1, lt, fun h => pos (congrArg Fin.val h), m, mem, ok⟩
  · rintro ⟨valid, lt, pos, m, hm, eq, matched⟩
    refine ⟨_, lt, fun e => pos (Fin.ext e), ?_, ⟨m, (TSet.toList_contains_iff _ _).mpr hm⟩, ?_⟩
    · rintro ⟨w, hw⟩
      have mem := (TSet.toList_contains_iff _ _).mp hw
      have vv := valid w mem
      have pp := maxBound w mem
      cases w <;> simp [prior, response] at pp vv ⊢
      exact pp
    · cases m <;> simp [prior, same] at eq matched ⊢
      exact ⟨eq, matched⟩

variable [∀ (a : A) (q : Q), Decidable (a ∈ q)]

def covers (q : Q) (xs : List M) : Bool :=
  (Enumeration.allValues : List A).all fun a =>
    !(decide (a ∈ q)) || xs.any fun m =>
      match m with | .phase1b acc .. => decide (acc = a) | _ => false

theorem covers_iff (s : S) (q : Q) (l : L) :
    covers q (TSet.toList l) = true ↔ quorumCovered q l ({} : R) s := by
  cases s
  have impl (p q : Prop) : (¬ p ∨ q) ↔ (p → q) := by grind
  simp [covers, Enumeration.complete, impl]
  constructor
  · intro h a ha
    obtain ⟨m, hm, e⟩ := h a ha
    exact ⟨⟨m, (TSet.toList_contains_iff _ _).mpr hm⟩, e⟩
  · intro h a ha
    obtain ⟨⟨m, hm⟩, e⟩ := h a ha
    exact ⟨m, (TSet.toList_contains_iff _ _).mp hm, e⟩

def flag (b : Bool) : BitVec 64 := if b then 1 else 0
def word {n : Nat} (b : BallotTy n) := BitVec.ofNat 64 b.val

def allowed (q : Q) (b : B) (v : V) (xs : List M) : BitVec 64 :=
  let r := scan v xs
  accept (flag (r.valid && covers q xs)) (word r.greatest) (flag r.matched) (word b)

private theorem flag_ne (x : Bool) : flag x ≠ 0 ↔ x = true := by cases x <;> decide

private theorem word_zero {n : Nat} (bound : n + 2 ≤ 2^64) (x : BallotTy n) :
    word x = 0 ↔ x = 0 := by
  rw [word, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt bound),
    Fin.ext_iff]
  rfl

private theorem cmp {n : Nat} (bound : n + 2 ≤ 2^64) (x y : BallotTy n) :
    word x < word y ↔ x < y := by
  rw [word, word, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt bound), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt bound)]
  rfl

theorem allowed_iff (s : S) (q : Q) (b : B) (v : V) (l : L) (bound : n + 2 ≤ 2^64) :
    allowed q b v (TSet.toList l) = 1 ↔
      quorumCovered q l ({} : R) s ∧
        (allNoBallot l ({} : R) s ∨ validBallotExists l b v ({} : R) s) := by
  rw [← covers_iff, no_vote s v, has_vote]
  simp only [allowed, accept, flag_ne, Bool.and_eq_true, word_zero bound, cmp bound]
  split <;> grind

variable [Display V] [Enumeration V] [Display Q] [Enumeration Q]
  [Display L] [Display C] [Enumeration C]

def proposals (b : B) (s : S) : TsilT (PeDivM (List Choice)) (Except Int PUnit × S) :=
  if b ≠ 0 ∧ ¬ ∃ v, TSet.contains (Msg.phase2a b v : M) (s.msgs : L) = true then
    (Enumeration.allValues : List V).flatMap fun v =>
      (Enumeration.allValues : List Q).flatMap fun q =>
        (Enumeration.allValues : List C).flatMap fun c =>
          let xs := TSet.toList (replies b c s)
          if allowed q b v xs = 1 then [([], DivM.res (.ok PUnit.unit,send b v s))] else []
  else []

theorem proposals_correct (b : B) (s : S) (bound : n + 2 ≤ 2^64) :
    run2a b s = proposals b s := by
  rw [propose_correct]
  unfold proposals
  split
  · rename_i h
    unfold canPropose at h
    rw [ite_eq_left h]
    unfold candidates
    congr 1
    funext v
    congr 1
    funext q
    congr 1
    funext c
    dsimp only
    split
    · rename_i hq
      rw [ite_eq_left ((allowed_iff s q b v _ bound).mpr hq)]
    · rename_i hq
      rw [ite_eq_right (mt (allowed_iff s q b v _ bound).mp hq)]
  · rename_i h
    unfold canPropose at h
    rw [ite_eq_right h]

end PaxosPropose
