import Spec
import CompCert4Lean.Cfrontend.Clight

open CompCert4Lean
open Foundation.Numbers.Rocq.Coq Lib.Integers

namespace CachedMapShard.Clight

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

private theorem word_mul (x y : BitVec 64) :
    WordCore.mul (word x) (word y) = word (x * y) := by
  apply WordCore.ext
  change Int64.unsigned (Int64.repr (ZArith.BinInt.Z.mul (Int64.unsigned (word x))
    (Int64.unsigned (word y)))) = Int64.unsigned (word (x * y))
  rw [unsigned_word, unsigned_word, unsigned_word]
  simp only [ZArith.BinInt.Z.mul, ofNatZ, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt]
  exact unsigned_repr_nat (x.toNat * y.toNat)

private theorem word_shru (x : BitVec 64) :
    WordCore.shru (word x) (word 48) = word (x >>> 48) := by
  change Int64.repr (ZArith.BinInt.Z.shiftr (Int64.unsigned (word x))
    (Int64.unsigned (word 48))) = Int64.repr (ofNatZ (x >>> 48).toNat)
  rw [unsigned_word, unsigned_word, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have shift (n d : Nat) : ZArith.BinInt.Z.shiftr (ofNatZ n) (ofNatZ d) = ofNatZ (n / 2 ^ d) := by
    simp only [ZArith.BinInt.Z.shiftr, ofNatZ, ZArith.BinInt.Z.of_nat, intOfZ_zOfInt,
      Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact congrArg zOfInt Int.ofNat_ediv_ofNat
  rw [shift]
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

/-- Hand-written Clight AST for `cache_slot`. The unadorned 48 has C type int. -/
def cacheSlot : function :=
  let product := Ebinop .Omul (Etempvar arg u64) (Econst_long (word 0x9e3779b97f4a7c15) u64) u64
  let shift := Econst_int (Lib.Integers.Int.repr (ofNatZ 48)) type_int32s
  { fn_return := u64
    fn_callconv := cc_default
    fn_params := [(arg, u64)]
    fn_vars := []
    fn_temps := []
    fn_body := Sreturn (some (Ebinop .Oshr product shift u64)) }

/-- A defined Clight execution of the hash index for every input, with
unchanged memory and no events. Parsing and compilation are outside the theorem. -/
theorem correct (xi : ExternalCalls) (ge : genv) (m : mem)
    (k : cont) (hk : is_call_cont k) (h : BitVec 64) :
    star (step2 xi) ge (.Callstate (.Internal cacheSlot) [.Vlong (word h)] k m)
      E0 (.Returnstate (.Vlong (word (slot h))) k m) := by
  let le := PTree.set arg (.Vlong (word h)) (PTree.empty val)
  have he : function_entry2 ge cacheSlot [.Vlong (word h)] m empty_env le m := by
    refine .intro (.nil _) (.cons _ (by simp) (.nil _)) ?_ (.nil _ _) rfl
    intro a b _ hb
    cases hb
  refine star_step _ E0 (step_internal_function _ _ _ _ _ _ _ he) ?_ rfl
  have hc : call_cont k = k := by cases k <;> simp_all [is_call_cont, call_cont]
  refine star_step _ E0 (step_return_1 _ _ _ _ _ _ (.Vlong (word (slot h))) _ m
    ?_ rfl rfl) ?_ rfl
  · rw [slot, ← word_shru, ← word_mul]
    exact .binary _ _ _ _ _ _ _
      (.binary _ _ _ _ _ _ _ (.eval_Etempvar _ _ _ rfl) (.const_long _ _) rfl)
      (.const_int _ _) rfl
  · rw [hc]
    exact .star_refl _

end CachedMapShard.Clight
