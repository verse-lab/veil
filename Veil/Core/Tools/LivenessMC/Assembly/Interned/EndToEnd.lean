module

public import Execution
public import Labels
public import FairScan

@[expose] public section

namespace GenericLasso.Interned

theorem driver_eq {τ : Type} : @fairDfsWith (@run) mix τ = reference := by
  rw [fairDfsWith_eq]
  funext cs regions expand st aux stack
  exact dfs_eq cs regions expand st aux stack

/-- Specializing the properties, actions, DFS loop and Streett scan
preserves the complete observable result of the original interned checker.
This also covers the initial and pruned searches, reconstruction and
any fallback selected by Lasso. -/
theorem exact_result {Frame CPU ρ σ κ : Type}
    {k : Frame → Kernel CPU} (blocks : ∀ f, Blocks (k f)) (m : LassoSpec.Model ρ σ κ)
    {l : Labels σ κ} {pack : σ → Word} {unpack : Word → Option (κ × σ)}
    {next : Word → Word → Word}
    (predicates : l.Correct m) (actions : GenericLasso.Implements m pack unpack next) :
    solve m (fairDfsWith (machineLoop k) mix) l (decodeActions pack unpack next) = m.check := by
  rw [machineLoop_eq blocks]
  exact solve_eq m driver_eq predicates actions.actions

end GenericLasso.Interned
