module

public meta import Lean

public meta section

namespace Veil

register_simp_attr smtSimp

/-- The operations of instances fixed by `prove_on_instantiation`, unfolded
for the VCs where SMT sees them (see `veil.proofInstantiation.unfoldHypotheses`). -/
register_simp_attr proofInstSimp

end Veil
