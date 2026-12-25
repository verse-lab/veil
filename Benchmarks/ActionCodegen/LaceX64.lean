module

public import Contract
public import Kraken.X64.OmniSemantics
public import Kraken.X64.SysV

@[expose] public section

namespace LaceSpec

def X64 : Target where
  instruction := Instr
  constant := ConstExpr
  registers := MachineData
  step := step1
  call := Kraken.X64.SysV.Call
  ret := Kraken.X64.SysV.Ret
  first := Kraken.X64.SysV.ArgU64
  second := fun t addr => t.regs.rsi.toBitVec = addr
  result := Kraken.X64.SysV.RetU64

end LaceSpec
