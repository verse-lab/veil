module

public import Std

@[expose] public section

namespace GenericLasso.Interned

abbrev Mix := UInt64 → UInt64 → UInt64 → UInt64

/-- Within a Streett component, the low region bits must hold on every
internal edge. Each high mark bit only has to appear on some edge. -/
def mix (acc bits mask : UInt64) : UInt64 :=
  (acc ||| bits) ^^^ ((acc ^^^ bits) &&& mask)

end GenericLasso.Interned
