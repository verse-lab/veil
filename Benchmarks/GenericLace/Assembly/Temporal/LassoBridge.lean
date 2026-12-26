/-! Lean generates the interpreter's boxed wrapper for the two-word ABI.
The wrapper and loader are outside the Kraken proof. -/

@[extern "lasso_next"]
opaque lassoNext (key index : UInt64) : UInt64
