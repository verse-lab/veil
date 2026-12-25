module

public import Binary.Equality
public import Binary.DecodeArm64
public import Binary.LegalArm64

@[expose] public section
namespace LaceSpec.Binary

def loadElf := load (cpu := LaceSpec.Arm64) 183 Arm64.decode

def semantics : Semantics LaceSpec.Arm64 where
  effects := fun e s => Executable.step e s .done
  step := rfl
  legal := legalArm64
  stop := stopArm64
  single := singleArm64

end LaceSpec.Binary
