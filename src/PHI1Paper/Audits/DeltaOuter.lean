module

import all PHI1Paper.BisectorBallVolume
import all PHI1Paper.CatalogGrid
import all PHI1Paper.CatalogPacking
import all PHI1Paper.ChartVolumeBounds
import all PHI1Paper.CodedRows
import all PHI1Paper.DiagonalBudget
import all PHI1Paper.GlobalOuterNull
import all PHI1Paper.InvariantMean
import all PHI1Paper.LocalBallBounds
import all PHI1Paper.NamedPacking
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.BisectorBallVolume, `PHI1Paper.CatalogGrid, `PHI1Paper.CatalogPacking, `PHI1Paper.ChartVolumeBounds, `PHI1Paper.CodedRows, `PHI1Paper.DiagonalBudget, `PHI1Paper.GlobalOuterNull, `PHI1Paper.InvariantMean, `PHI1Paper.LocalBallBounds, `PHI1Paper.NamedPacking]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.AtMost, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtMost.increase, `PhiMeans.ChoiceFree.PHI1.Hausdorff.BallControl, `PhiMeans.ChoiceFree.PHI1.Hausdorff.BorelBounds, `PhiMeans.ChoiceFree.PHI1.Hausdorff.CatalogBudget, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ChartGrowth, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ChartGrowth.ball, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Eligible, `PhiMeans.ChoiceFree.PHI1.Hausdorff.InCatalog, `PhiMeans.ChoiceFree.PHI1.Hausdorff.IsometryInvariant, `PhiMeans.ChoiceFree.PHI1.Hausdorff.IsometryInvariant.covariant, `PhiMeans.ChoiceFree.PHI1.Hausdorff.LocalBallGrowth, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NamedBudget, `PhiMeans.ChoiceFree.PHI1.Hausdorff.atMost_zero, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisectorCell, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_budget, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_chart_law, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_chart_volume, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_lipschitz_image, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_local_volume, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_outer_zero, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bounded_named_grid, `PhiMeans.ChoiceFree.PHI1.Hausdorff.catalogCell, `PhiMeans.ChoiceFree.PHI1.Hausdorff.catalog_indices, `PhiMeans.ChoiceFree.PHI1.Hausdorff.catalog_lower, `PhiMeans.ChoiceFree.PHI1.Hausdorff.catalog_packing, `PhiMeans.ChoiceFree.PHI1.Hausdorff.coded_grid_cost, `PhiMeans.ChoiceFree.PHI1.Hausdorff.coded_rows, `PhiMeans.ChoiceFree.PHI1.Hausdorff.compact_ball_growth, `PhiMeans.ChoiceFree.PHI1.Hausdorff.countable_named_union, `PhiMeans.ChoiceFree.PHI1.Hausdorff.decodedPatch, `PhiMeans.ChoiceFree.PHI1.Hausdorff.decodedRadius, `PhiMeans.ChoiceFree.PHI1.Hausdorff.disjoint_allocations, `PhiMeans.ChoiceFree.PHI1.Hausdorff.eligible_exists, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_ball_bound, `PhiMeans.ChoiceFree.PHI1.Hausdorff.fromFinite, `PhiMeans.ChoiceFree.PHI1.Hausdorff.invariant_ball_positive, `PhiMeans.ChoiceFree.PHI1.Hausdorff.invariant_symm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.named_packing, `PhiMeans.ChoiceFree.PHI1.Hausdorff.named_volume_zero, `PhiMeans.ChoiceFree.PHI1.Hausdorff.prefix_add, `PhiMeans.ChoiceFree.PHI1.Hausdorff.prefix_diagonal, `PhiMeans.ChoiceFree.PHI1.Hausdorff.prefix_le, `PhiMeans.ChoiceFree.PHI1.Hausdorff.prefix_mark, `PhiMeans.ChoiceFree.PHI1.Hausdorff.prefix_zero, `PhiMeans.ChoiceFree.PHI1.Hausdorff.pushCell, `PhiMeans.ChoiceFree.PHI1.Hausdorff.rectangle, `PhiMeans.ChoiceFree.PHI1.Hausdorff.rectangle_add, `PhiMeans.ChoiceFree.PHI1.Hausdorff.rectangle_point, `PhiMeans.ChoiceFree.PHI1.Hausdorff.window_inter_total, `PhiMeans.ChoiceFree.PHI1.Hausdorff.window_mass]
    true "PHI1Paper.Audits.DeltaOuter"
