module

public import Examples.TLA.Paxos
public import Consistency

/-!
Meaning of the vote bitmap in terms of the original Veil Paxos instance.
The relation excludes votes at the zero sentinel, which has no physical lane.
The other fields and the unused high and padding bits are unconstrained.
-/

@[expose] public section
open Veil Paxos
namespace PaxosVotes

abbrev A := Fin 3
abbrev Q := MinQuorum A
abbrev M := OrdList (PaxosMsg A A 3)
abbrev Fields := FieldConcreteType A A Q 3 M (OrdList A)
abbrev S := Paxos.State Fields
def instanceTheory : Paxos.Theory A A Q 3 M (OrdList A) := {}

abbrev voted (s : S) (a v : A) (b : Fin 5) : Prop :=
  Paxos.VotedForIn (χ := Fields) (acceptor := A) (value := A) (quorum := Q)
    (maxBallot := 3) (MsgSet := M) (AcceptorSet := OrdList A) a v b instanceTheory s

abbrev consistent (s : S) : Prop :=
  Paxos.Consistency (χ := Fields) (acceptor := A) (value := A) (quorum := Q)
    (maxBallot := 3) (MsgSet := M) (AcceptorSet := OrdList A) instanceTheory s

def Represents (x : BitVec 64) (s : S) : Prop :=
  ∀ a v b, voted s a v b ↔
    b ≠ 0 ∧ x.getLsbD (16 * a.val + 4 * (b.val - 1) + v.val) = true

private theorem quorum (p : A → Prop) :
    (∃ q : Q, ∀ a ∈ q, p a) ↔
      (p 0 ∧ p 1) ∨ ((p 0 ∨ p 1) ∧ p 2) := by
  have pairs : ∀ bits : BitVec 3, bits.popCount = 2 →
      bits = 3 ∨ bits = 5 ∨ bits = 6 := by decide +kernel
  have indices : ∀ a : A, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
  constructor
  · rintro ⟨⟨⟨bits⟩, h⟩, hp⟩
    rcases pairs bits h with rfl | rfl | rfl
    · refine .inl ⟨hp 0 ?_, hp 1 ?_⟩ <;> simp only [BitVecAsFinset.mem_val] <;> decide +kernel
    · refine .inr ⟨.inl (hp 0 ?_), hp 2 ?_⟩ <;> simp only [BitVecAsFinset.mem_val] <;> decide +kernel
    · refine .inr ⟨.inr (hp 1 ?_), hp 2 ?_⟩ <;> simp only [BitVecAsFinset.mem_val] <;> decide +kernel
  · rintro (⟨h0,h1⟩ | ⟨h0 | h1,h2⟩)
    · refine ⟨⟨⟨3⟩, by decide⟩, fun a ha => ?_⟩
      rcases indices a with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact False.elim ((by decide : (2 : A) ∉ (⟨⟨3⟩, by decide⟩ : Q)) ha)
    · refine ⟨⟨⟨5⟩, by decide⟩, fun a ha => ?_⟩
      rcases indices a with rfl | rfl | rfl
      · exact h0
      · exact False.elim ((by decide : (1 : A) ∉ (⟨⟨5⟩, by decide⟩ : Q)) ha)
      · exact h2
    · refine ⟨⟨⟨6⟩, by decide⟩, fun a ha => ?_⟩
      rcases indices a with rfl | rfl | rfl
      · exact False.elim ((by decide : (0 : A) ∉ (⟨⟨6⟩, by decide⟩ : Q)) ha)
      · exact h1
      · exact h2

def chosen (s : S) (v : A) : Prop := ∃ b : Fin 5, ∃ q : Q, ∀ a ∈ q, voted s a v b
theorem consistent_eq (s : S) :
    consistent s ↔ ∀ v w, chosen s v ∧ chosen s w → v = w := by
  cases s
  rfl

private def decisions (x : BitVec 64) : BitVec 64 :=
  let b := x >>> 16
  let c := x >>> 32
  let m := ((x &&& b) ||| ((x ||| b) &&& c)) &&& 0xffff
  let pairs := m ||| (m >>> 8)
  (pairs ||| (pairs >>> 4)) &&& 7

-- Use the same order as the two successive shifts in decisions.
private theorem ballot_cases (p : Fin 5 → Prop) :
    (∃ b, p b) ↔ p 0 ∨ p 1 ∨ p 3 ∨ p 2 ∨ p 4 := by
  constructor
  · rintro ⟨b,h⟩
    have all : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases all b with rfl | rfl | rfl | rfl | rfl <;> simp [h]
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨3,h⟩
    · exact ⟨2,h⟩
    · exact ⟨4,h⟩

private theorem decision_iff {x : BitVec 64} {s : S} (h : Represents x s) (v : A) :
    (decisions x).getLsbD v.val = true ↔ chosen s v := by
  unfold chosen
  unfold Represents at h
  simp only [quorum, ballot_cases, h, decisions, BitVec.getLsbD_and,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, Bool.or_eq_true, Bool.and_eq_true]
  have casesV : ∀ i : A, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases casesV v with rfl | rfl | rfl <;> simp +decide [or_assoc] <;> rfl

private theorem at_most_one (d : BitVec 64) (small : d.toNat ≤ 7) :
    d &&& (d - 1) = 0 ↔
      ∀ v w : A, d.getLsbD v.val = true ∧ d.getLsbD w.val = true → v = w := by
  have casesD : ∀ i : Fin 8,
      let m := BitVec.ofNat 64 i.val
      m &&& (m - 1) = 0 ↔
        ∀ v w : A, m.getLsbD v.val = true ∧ m.getLsbD w.val = true → v = w := by
    decide +kernel
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using casesD ⟨d.toNat, by omega⟩

/-- Zero from the assembly's bit-vector expression means exactly the original
    Veil Consistency invariant, including states with conflicting votes. -/
theorem check_iff {x : BitVec 64} {s : S} (h : Represents x s) :
    check x = 0 ↔ consistent s := by
  have small : (decisions x).toNat ≤ 7 := by
    unfold decisions
    rw [BitVec.toNat_and]
    exact Nat.and_le_right
  change decisions x &&& (decisions x - 1) = 0 ↔ _
  simp only [at_most_one _ small, decision_iff h, consistent_eq]

end PaxosVotes
#print axioms PaxosVotes.check_iff
