module

/-!
Pack 64-bit model replies without allocating a Lean object per word.
The compiled checker targets little-endian x86-64 and ARM64. The native
implementation copies all bits, including arbitrary hash and mask values.
-/

public section
namespace Veil.LivenessMC.Assembly.Rows

/-- Append a little-endian word. The caller normally reserves the whole row.
When the buffer is shared or full, preserve the original using Lean's
copy-on-write operation before appending. -/
@[extern c inline "({
  lean_object *a = #1;
  size_t n = lean_sarray_size(a);
  size_t end = lean_usize_add_checked(n, 8);
  size_t cap = lean_sarray_capacity(a);
  if (!lean_is_exclusive(a) || end > cap)
    a = lean_copy_sarray(a, end > cap ? lean_usize_add_checked(n, end) : cap);
  uint64_t word = #2;
  __builtin_memcpy(lean_sarray_cptr(a) + n, &word, 8);
  lean_sarray_set_size(a, end);
  a;
})"]
def pushWord (a : ByteArray) (u : UInt64) : ByteArray :=
  let a := (a.push u.toUInt8).push (u >>> 8).toUInt8
  let a := (a.push (u >>> 16).toUInt8).push (u >>> 24).toUInt8
  let a := (a.push (u >>> 32).toUInt8).push (u >>> 40).toUInt8
  (a.push (u >>> 48).toUInt8).push (u >>> 56).toUInt8

end Veil.LivenessMC.Assembly.Rows
