module

public import Contract
public import Kraken.AArch64.OmniSemantics
public import Kraken.AArch64.AAPCS64

@[expose] public section

namespace LaceSpec

def Arm64 : Target where
  instruction := Instr
  constant := ConstExpr
  registers := MachineData
  step := step1
  call := Kraken.AArch64.AAPCS64.Call
  ret := Kraken.AArch64.AAPCS64.Ret
  first := Kraken.AArch64.AAPCS64.ArgU64
  second := fun t addr => t.regs.X1.toBitVec = addr
  result := Kraken.AArch64.AAPCS64.RetU64

end LaceSpec
