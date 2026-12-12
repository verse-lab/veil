module

public import Veil

public section

/-! # `prove_on_instantiation`

The VCs are stated on an instantiation of some of the module's parameters,
while SMT proves them on the module with the parameters abstract, except those
named in `smt_sees` / `smt_sees_for`.
-/

/-! ## A sequence sort fixed to `List`, hidden from SMT

SMT proves the VCs from the class laws; the one VC proved by hand sees `List`. -/

class TestSeq (seq : Type) (elem : outParam Type) where
  sempty : seq
  slen : seq → Int
  snth : seq → Int → elem
  ssnoc : seq → elem → seq
  sapp : seq → seq → seq
  slen_nonneg : ∀ s, 0 ≤ slen s
  slen_empty : slen sempty = 0
  slen_snoc : ∀ s e, slen (ssnoc s e) = slen s + 1
  snth_snoc_lt : ∀ s e (k : Int), 1 ≤ k → k ≤ slen s → snth (ssnoc s e) k = snth s k
  snth_snoc_last : ∀ s e, snth (ssnoc s e) (slen s + 1) = e
  slen_app : ∀ s t, slen (sapp s t) = slen s + slen t

instance listSeq {α : Type} [Inhabited α] : TestSeq (List α) α where
  sempty := []
  slen l := l.length
  snth l k := l.getD (k - 1).toNat default
  ssnoc l e := l ++ [e]
  sapp l m := l ++ m
  slen_nonneg l := by simp
  slen_empty := by simp
  slen_snoc l e := by simp
  snth_snoc_lt l e k h1 h2 := by
    have : k.toNat - 1 < l.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left this]
  snth_snoc_last l e := by simp [List.getD_eq_getElem?_getD]
  slen_app l m := by simp

veil module ListQueue

type node
type msgq
instantiate sq : TestSeq msgq node
open TestSeq

individual q : msgq
individual p : msgq
relation sent : node → Bool

#gen_state

prove_on_instantiation { msgq := List node }

after_init {
  q := sempty
  p := sempty
  sent N := false
}

action send (n : node) {
  sent n := true
  q := ssnoc q n
}

action flush {
  q := sapp q p
  p := sempty
}

invariant [q_sent] 1 ≤ K → K ≤ slen q → sent (snth q K)
invariant [p_sent] 1 ≤ K → K ≤ slen p → sent (snth p K)

#gen_spec

/-- error: prove_on_instantiation must come before #gen_spec (it changes the verification conditions #gen_spec generates) -/
#guard_msgs in
prove_on_instantiation { msgq := List node }

-- The goal is about `List node`: `slen` is `List.length`, `snth` is `getD`.
prove_veil_invariant_goal flush q_sent using wp by
  obtain ⟨hq, hp⟩ := hinv
  intro h1 h2
  by_cases hk : K ≤ List.length st.q
  · have hlt : K.toNat - 1 < List.length st.q := by omega
    rw [List.getElem?_append_left hlt]
    exact hq K h1 hk
  · have hge : List.length st.q ≤ K.toNat - 1 := by omega
    rw [List.getElem?_append_right hge]
    have := hp (K - List.length st.q) (by omega) (by omega)
    have e : (K - ↑(List.length st.q)).toNat - 1 = K.toNat - 1 - List.length st.q := by omega
    rwa [e] at this

#guard_msgs(drop warning, drop info) in
#check_invariants

end ListQueue

/-! ## An order fixed to `Int`, seen by SMT for one VC

The class is too weak to show that `tick` preserves `cur_le_hi` (no
discreteness); `Int` arithmetic shows it. -/

class Counter (t : Type) where
  le : t → t → Bool
  succ : t → t
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_succ : ∀ x, le x (succ x)

instance intCounter : Counter Int where
  le x y := decide (x ≤ y)
  succ x := x + 1
  le_refl x := by simp
  le_trans x y z h1 h2 := by simp at *; omega
  le_succ x := by simp; omega

veil module IntCounter

type pos
instantiate ctr : Counter pos
open Counter

individual cur : pos
individual hi : pos

#gen_state

/-- error: `node` is not a parameter of this module -/
#guard_msgs in
prove_on_instantiation { node := Int }

prove_on_instantiation { pos := Int }

after_init {
  cur := hi
}

action tick {
  require cur ≠ hi
  cur := succ cur
}

action grow {
  hi := succ hi
}

invariant [cur_le_hi] le cur hi

/-- error: smt_sees_for: `msgq` is not instantiated by prove_on_instantiation -/
#guard_msgs in
smt_sees_for tick cur_le_hi { msgq }

smt_sees_for tick cur_le_hi { pos }

#gen_spec

#guard_msgs(drop warning, drop info) in
#check_invariants

end IntCounter

/-! ## A value can only mention parameters declared before its own -/

veil module DeclarationOrder

type msgq
type elem
individual q : msgq

#gen_state

/-- error: the value of `msgq` mentions `elem`, which is declared after `msgq`; a value can only mention parameters declared before it, so declare `msgq` after `elem` -/
#guard_msgs in
prove_on_instantiation { msgq := List elem }

end DeclarationOrder
