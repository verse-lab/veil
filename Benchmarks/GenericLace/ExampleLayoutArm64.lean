module

public import EncodingArm64
public import ExampleArm64

@[expose] public section

namespace GenericLace.Native.Arm64
open Kraken (WellFormedLayout)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

@[instance_reducible]
def safeLayout (address : Int64) : WellFormedLayout (prog exampleCode) where
  start := address
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    change @Kraken.Program.size _ _ (prog exampleCode) ⟨0, fun _ => 4, fun _ => by decide⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

@[instance_reducible]
def faultLayout (address : Int64) : WellFormedLayout (prog faultCode) where
  start := address
  instrSize _ := 4
  instrSize_pos _ := by decide
  no_overflow := by
    change @Kraken.Program.size _ _ (prog faultCode) ⟨0, fun _ => 4, fun _ => by decide⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

end GenericLace.Native.Arm64
