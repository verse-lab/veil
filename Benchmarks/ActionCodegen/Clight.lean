import Spec
import CompCert4Lean.Cfrontend.Clight

open CompCert4Lean
open Foundation.Numbers.Rocq.Coq Lib.Integers

namespace ActionCodegen.Clight

private abbrev ofNatZ := ZArith.BinInt.Z.of_nat

/-- The CompCert bit pattern for an unsigned long long. -/
def word (x : BitVec 64) : int64 := Int64.ofFin x.toFin

private theorem unsigned_repr_nat (n : Nat) :
    Int64.unsigned (Int64.repr (ofNatZ n)) =
      ofNatZ (n % 2 ^ 64) := by
  rw [Int64.unsigned_repr_eq_proof]
  change zOfInt (intOfZ (zOfInt (.ofNat n)) % Int.ofNat (2 ^ 64)) = _
  rw [intOfZ_zOfInt]
  rfl

private theorem unsigned_word (x : BitVec 64) :
    Int64.unsigned (word x) = ofNatZ x.toNat := by
  exact (unsigned_repr_nat x.toNat).trans (congrArg _ (Nat.mod_eq_of_lt x.isLt))

private theorem val_word (x : BitVec 64) : (word x).val = x.toNat :=
  (congrArg ZArith.BinInt.Z.to_nat (unsigned_word x)).trans (ZArith.Znat.Nat2Z.id _)

private theorem word_or (x y : BitVec 64) :
    WordCore.or (word x) (word y) = word (x ||| y) := by
  change Int64.repr (ofNatZ ((word x).val ||| (word y).val)) = _
  rw [val_word, val_word]
  rfl

private theorem word_and (x y : BitVec 64) :
    WordCore.and (word x) (word y) = word (x &&& y) := by
  change Int64.repr (ofNatZ ((word x).val &&& (word y).val)) = _
  rw [val_word, val_word]
  rfl

private theorem word_eq (x y : BitVec 64) :
    WordCore.cmpu .Ceq (word x) (word y) = decide (x = y) := by
  change decide ((word x).intval = (word y).intval) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hv := congrArg WordCore.Word.val (WordCore.ext h)
    rw [val_word, val_word] at hv
    exact BitVec.eq_of_toNat_eq hv
  · rintro rfl
    rfl

open Flocq.IEEE754.Binary

-- Clight takes the two floating-point certificates even for integer-only code.
local instance : BinaryNormalizeCertificate (ofNatZ 53) (ofNatZ 1024) :=
  @binary64_normalize_certificate_proof (by change (0 : Int) < 53; decide)
    ⟨by change (53 : Int) < 1024; decide⟩
local instance : BinaryNormalizeCertificate (ofNatZ 24) (ofNatZ 128) :=
  @binary32_normalize_certificate_proof (by change (0 : Int) < 24; decide)
    ⟨by change (24 : Int) < 128; decide⟩

open Common.AST Common.Values Common.Memory Common.Events Common.Smallstep
open Common.ExternalCalls Cfrontend.Ctypes Cfrontend.Clight Lib.Maps

private def u64 : type := .Tlong .Unsigned noattr
private def arg : ident := xH

private def lit (n : BitVec 64) : expr := .Econst_long (word n) u64

/-- Hand-written Clight template for `action_step`. The masks and values
are unsigned long long constants, and the only argument is the state. -/
def actionStep (g v w b : BitVec 64) : function :=
  let x := Etempvar arg u64
  let guard := Ebinop .Oeq (Ebinop .Oand x (lit g) u64) (lit v) type_int32s
  let update := Ebinop .Oor (Ebinop .Oand x (lit w) u64) (lit b) u64
  { fn_return := u64
    fn_callconv := cc_default
    fn_params := [(arg, u64)]
    fn_vars := []
    fn_temps := []
    fn_body := Sifthenelse guard (Sreturn (some update)) (Sreturn (some (lit 0xffffffffffffffff))) }

-- Let the two subproofs infer the intermediate values and syntax.
private theorem binary {ge e le m op a b ty u v w}
    (ha : eval_expr ge e le m a u) (hb : eval_expr ge e le m b v)
    (h : Cfrontend.Cop.sem_binary_operation ge.genv_cenv op u (typeof a) v (typeof b) m = some w) :
    eval_expr ge e le m (Ebinop op a b ty) w :=
  .binary _ _ _ _ _ _ _ ha hb h

/-- A defined Clight execution from call to return for every specialization
and input, with memory unchanged and no events. Parsing and compilation are
outside this theorem. -/
theorem correct (g v w b : BitVec 64) (xi : ExternalCalls) (ge : genv) (m : mem)
    (k : cont) (hk : is_call_cont k) (x : BitVec 64) :
    star (step2 xi) ge (.Callstate (.Internal (actionStep g v w b)) [.Vlong (word x)] k m)
      E0 (.Returnstate (.Vlong (word (ActionCodegen.step g v w b x))) k m) := by
  let le := PTree.set arg (.Vlong (word x)) (PTree.empty val)
  have he : function_entry2 ge (actionStep g v w b) [.Vlong (word x)] m empty_env le m := by
    refine .intro (.nil _) (.cons _ (by simp) (.nil _)) ?_ (.nil _ _) rfl
    intro a b _ hb
    cases hb
  refine star_step _ E0 (step_internal_function _ _ _ _ _ _ _ he) ?_ rfl
  let enabled := decide (x &&& g = v)
  refine star_step _ E0 (step_ifthenelse _ _ _ _ _ _ _ _ (Val.of_bool enabled) enabled ?_ ?_) ?_ rfl
  · unfold enabled
    rw [← word_eq, ← word_and]
    exact binary (binary (.eval_Etempvar _ _ _ rfl) (.const_long _ _) rfl) (.const_long _ _) rfl
  · cases enabled <;> rfl
  have hc : call_cont k = k := by cases k <;> simp_all [is_call_cont, call_cont]
  by_cases h : x &&& g = v
  all_goals
    simp only [enabled, h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine star_step _ E0 (step_return_1 _ _ _ _ _ _ (.Vlong (word (ActionCodegen.step g v w b x)))
      _ m ?_ rfl rfl) (by rw [hc]; exact .star_refl _) rfl
    simp [ActionCodegen.step, h]
  · rw [← word_or, ← word_and]
    exact binary (binary (.eval_Etempvar _ _ _ rfl) (.const_long _ _) rfl) (.const_long _ _) rfl
  · exact .const_long _ _

end ActionCodegen.Clight
