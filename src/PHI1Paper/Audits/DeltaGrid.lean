module

import all PHI1Paper.FiniteMesh
import all PHI1Paper.FinitePacking
import all PHI1Paper.FiniteSeparation
import all PHI1Paper.GridCost
import all PHI1Paper.GridTheorems
import all PHI1Paper.GridVolume
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.FiniteMesh, `PHI1Paper.FinitePacking, `PHI1Paper.FiniteSeparation, `PHI1Paper.GridCost, `PHI1Paper.GridTheorems, `PHI1Paper.GridVolume]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.Cells, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ClosedMesh, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ClosedMesh.avoid, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Covers, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bounded_null_grid, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_budget, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_from_grid, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_grid_cost, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_lower, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_partial, `PhiMeans.ChoiceFree.PHI1.Hausdorff.grid_bisector, `PhiMeans.ChoiceFree.PHI1.Hausdorff.grid_symm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.grid_windows, `PhiMeans.ChoiceFree.PHI1.Hausdorff.many_separation, `PhiMeans.ChoiceFree.PHI1.Hausdorff.mesh_packing, `PhiMeans.ChoiceFree.PHI1.Hausdorff.mesh_product, `PhiMeans.ChoiceFree.PHI1.Hausdorff.pair_separation, `PhiMeans.ChoiceFree.PHI1.Hausdorff.power_bound, `PhiMeans.ChoiceFree.PHI1.Hausdorff.scalar_mono, `PhiMeans.ChoiceFree.PHI1.Hausdorff.site_closed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.split_cells, `PhiMeans.ChoiceFree.PHI1.Hausdorff.window_grid]
    true "PHI1Paper.Audits.DeltaGrid"
