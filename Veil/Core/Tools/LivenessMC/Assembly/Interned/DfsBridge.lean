/-- Assembly loop with a Lean handler. The C adapter owns the closure and
the current state. Only the handler sees the representation of the state. -/
@[extern "veil_lasso_dfs"]
opaque nativeDfs {S : Type} (handler : S → UInt64 → S × UInt64) (s : S) (request : UInt64) :
  Option (S × UInt64)

@[extern "lasso_mix"]
opaque nativeMix (acc bits mask : UInt64) : UInt64

@[extern "lasso_label"]
opaque nativeLabel (input query : UInt64) : UInt64
