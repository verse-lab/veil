import Spec
import CompCert4Lean.Cfrontend.Clight

open CompCert4Lean
open Foundation.Numbers.Rocq.Coq Lib.Integers

namespace KeptMarks.Clight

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

private theorem word_xor (x y : BitVec 64) :
    WordCore.xor (word x) (word y) = word (x ^^^ y) := by
  change Int64.repr (ofNatZ ((word x).val ^^^ (word y).val)) = _
  rw [val_word, val_word]
  rfl

private theorem word_and (x y : BitVec 64) :
    WordCore.and (word x) (word y) = word (x &&& y) := by
  change Int64.repr (ofNatZ ((word x).val &&& (word y).val)) = _
  rw [val_word, val_word]
  rfl

private theorem word_add (x y : BitVec 64) :
    WordCore.add (word x) (word y) = word (x + y) := by
  apply WordCore.ext
  change Int64.unsigned (Int64.repr (ZArith.BinInt.Z.add (Int64.unsigned (word x))
    (Int64.unsigned (word y)))) = Int64.unsigned (word (x + y))
  rw [unsigned_word, unsigned_word, unsigned_word]
  simp only [ZArith.BinInt.Z.add, ofNatZ, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  exact unsigned_repr_nat (x.toNat + y.toNat)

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
private def tmp : ident := xO xH

private def lit (n : BitVec 64) : expr := .Econst_long (word n) u64

/-- A hand-written Clight AST for `mark_mask`, with both x and y in temporaries. -/
def markMask : function :=
  let y := Etempvar tmp u64
  let lo := Ebinop .Oand y (lit 0x7f7f7f7f7f7f7f7f) u64
  let sum := Ebinop .Oadd lo (lit 0x0101010101010101) u64
  { fn_return := u64
    fn_callconv := cc_default
    fn_params := [(arg, u64)]
    fn_vars := []
    fn_temps := [(tmp, u64)]
    fn_body := Ssequence
      (Sset tmp (Ebinop .Oxor (Etempvar arg u64) (lit 0xfefefefefefefefe) u64))
      (Sreturn (some (Ebinop .Oand (Ebinop .Oand sum y u64) (lit 0x8080808080808080) u64))) }

-- Let the two subproofs infer the intermediate values and syntax.
private theorem binary {ge e le m op a b ty u v w}
    (ha : eval_expr ge e le m a u) (hb : eval_expr ge e le m b v)
    (h : Cfrontend.Cop.sem_binary_operation ge.genv_cenv op u (typeof a) v (typeof b) m = some w) :
    eval_expr ge e le m (Ebinop op a b ty) w :=
  .binary _ _ _ _ _ _ _ ha hb h

/-- In Clight's semantics with parameters in temporaries, the call can run
to completion, returning the specified mask with memory unchanged and
an empty event trace. The C parser and compiler are outside this theorem. -/
theorem correct (xi : ExternalCalls) (ge : genv) (m : mem)
    (k : cont) (hk : is_call_cont k) (x : BitVec 64) :
    star (step2 xi) ge (.Callstate (.Internal markMask) [.Vlong (word x)] k m)
      E0 (.Returnstate (.Vlong (word (mask x))) k m) := by
  let le := PTree.set arg (.Vlong (word x)) (create_undef_temps markMask.fn_temps)
  have he : function_entry2 ge markMask [.Vlong (word x)] m empty_env le m := by
    refine .intro (.nil _) (.cons _ (by simp) (.nil _)) ?_ (.nil _ _) rfl
    intro a b ha hb
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hb
    intro h
    cases h
  refine star_step _ E0 (step_internal_function _ _ _ _ _ _ _ he) ?_ rfl
  refine star_step _ E0 (step_seq _ _ _ _ _ _ _) ?_ rfl
  refine star_step _ E0 (step_set _ _ _ _ _ _ _
    (.Vlong (word (x ^^^ 0xfefefefefefefefe))) ?_) ?_ rfl
  · rw [← word_xor]
    exact binary (.eval_Etempvar _ _ _ rfl) (.const_long _ _) rfl
  refine star_step _ E0 (step_skip_seq _ _ _ _ _ _) ?_ rfl
  have hc : call_cont k = k := by cases k <;> simp_all [is_call_cont, call_cont]
  refine star_step _ E0 (step_return_1 _ _ _ _ _ _ (.Vlong (word (mask x))) _ m
    ?_ rfl rfl) ?_ rfl
  · simp only [mask, ← word_and, ← word_add]
    exact binary
      (binary
        (binary
          (binary (.eval_Etempvar _ _ _ rfl) (.const_long _ _) rfl)
          (.const_long _ _) rfl)
        (.eval_Etempvar _ _ _ rfl) rfl)
      (.const_long _ _) rfl
  · rw [hc]
    exact .star_refl _

end KeptMarks.Clight
