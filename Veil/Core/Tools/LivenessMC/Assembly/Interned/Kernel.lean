module

public import DfsLoop
public import Kraken.OmniSemantics

@[expose] public section

namespace GenericLasso.Interned

/-- The CPU enters the loop with a request. At the single foreign call
boundary it offers that request to the frame handler. Execution continues
at resume with the original request and the handler's reply. -/
structure Kernel (CPU : Type) where
  step : CPU → (CPU → Prop) → Prop
  entry : UInt64 → CPU → Prop
  ask : UInt64 → CPU → Prop
  resume : UInt64 → UInt64 → CPU → Prop
  exit : UInt64 → CPU → Prop

variable {CPU S : Type}

structure Blocks (k : Kernel CPU) : Prop where
  empty : ∀ t, k.entry 5 t → Eventually k.step (k.exit 0) t
  found : ∀ t, k.entry 6 t → Eventually k.step (k.exit 1) t
  request : ∀ r t, r ≠ 5 → r ≠ 6 → k.entry r t → Eventually k.step (k.ask r) t
  next : ∀ r a t, k.resume r a t → Eventually k.step (k.entry (dispatch r a)) t

end GenericLasso.Interned
