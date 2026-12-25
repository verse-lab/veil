module

public import Binary.Equality
public import Binary.DecodeX64
public import Binary.LegalX64

@[expose] public section
namespace LaceSpec.Binary

def loadElf := load (cpu := LaceSpec.X64) 62 X64.decode

def semantics : Semantics LaceSpec.X64 where
  effects := fun e s => Executable.step e s .done
  step := rfl
  legal := legalX64
  stop := stopX64
  single := singleX64

end LaceSpec.Binary
