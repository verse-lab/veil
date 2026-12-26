module

public import EncodingX64
public import ExampleX64

@[expose] public section

namespace GenericLace.Native.X64
open Kraken (WellFormedLayout)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Encoding

def widths (fault : Bool) : List Nat :=
  [0,3,3,3,7, 0,4,2,3,4,4,2,4,4,3,4, 0,4,4,2,
    0,7,4,2,3,3,2,4,3,4,7,2, 0,4,2,4,2,4,4,2,3,4,3,4,3,4,4,
    0,4,2, 0,3,2, 0,3, 0,1, 0] ++
    (if fault then [3,4,4,2,7,2] else []) ++
    [0,4,2,4,2,7,2, 0,3,4,2, 0,3,3,4,3,4,4,3,6, if fault then 5 else 2]

def width (fault : Bool) (i : Nat) := max 1 ((widths fault)[i]?.getD 0)

end Encoding

@[instance_reducible] def safeLayout (address : Int64) : WellFormedLayout (prog exampleCode) where
  start := address
  instrSize := Encoding.width false
  instrSize_pos i := Nat.le_max_left _ _
  no_overflow := by
    change @Kraken.Program.size _ _ (prog exampleCode) ⟨0, Encoding.width false, fun _ => Nat.le_max_left _ _⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

@[instance_reducible] def faultLayout (address : Int64) : WellFormedLayout (prog faultCode) where
  start := address
  instrSize := Encoding.width true
  instrSize_pos i := Nat.le_max_left _ _
  no_overflow := by
    change @Kraken.Program.size _ _ (prog faultCode) ⟨0, Encoding.width true, fun _ => Nat.le_max_left _ _⟩ < 2^64
    decide +kernel
  unique_labels := by decide +kernel

end GenericLace.Native.X64
