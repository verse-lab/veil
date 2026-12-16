module

public import Veil
meta import Veil

-- The generated enumeration proof uses the private Lean name of the type.
-- Ordinary veil modules generate public types, so exercise the helper directly.
namespace PrivateEnum
open Lean Elab Command Veil in
run_cmd do
  let id := mkIdent `Color
  let elems := #[mkIdent `red, mkIdent `blue]
  let (_, cl) ← mkEnumAxiomatisation id elems
  elabCommand cl
  for decl in ← mkEnumConcreteType id elems do
    elabCommand decl

#guard (Color_EnumClass.blue : Color_IndT) == .blue
end PrivateEnum
