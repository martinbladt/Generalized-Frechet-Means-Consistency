module

import all PHI1Paper.TreeClusterCount
import all PHI1Paper.TreeConvexity
import all PHI1Paper.TreeDimension
import all PHI1Paper.TreeMaximal
import all PHI1Paper.TreeMetricPolytope
import all PHI1Paper.TreeCutDecomposition
import all PHI1Paper.TreeCellConvexity
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.TreeClusterCount, `PHI1Paper.TreeConvexity, `PHI1Paper.TreeDimension,
      `PHI1Paper.TreeMaximal, `PHI1Paper.TreeMetricPolytope, `PHI1Paper.TreeCutDecomposition,
      `PHI1Paper.TreeCellConvexity]
    #[`PHI1Paper.TreeClusterCount.laminar_length, `PHI1Paper.TreeClusterCount.hierarchy_length,
      `PHI1Paper.TreeConvexity.pseudo_of_ultra, `PHI1Paper.TreeConvexity.cone_subset_metricCone,
      `PHI1Paper.TreeConvexity.metricCone_convex, `PHI1Paper.TreeConvexity.pseudo_of_box,
      `PHI1Paper.TreeConvexity.slice_midpoint, `PHI1Paper.TreeConvexity.slice_not_convex,
      `PHI1Paper.TreeConvexity.cone_not_convex,
      `PHI1Paper.TreeDimension.support_count, `PHI1Paper.TreeDimension.ultrametric_support,
      `PHI1Paper.TreeDimension.slice_support,
      `PHI1Paper.TreeDimension.slice_full_support, `PHI1Paper.TreeDimension.slice_dimension,
      `PHI1Paper.TreeMaximal.laminar_extend, `PHI1Paper.TreeMaximal.proper_extend,
      `PHI1Paper.TreeMaximal.proper_complete, `PHI1Paper.TreeMaximal.hierarchy_not_maximal,
      `PHI1Paper.TreeMaximal.maximal_hierarchy_count, `PHI1Paper.TreeMaximal.cell_in_full_cell,
      `PHI1Paper.TreeMaximal.maximal_hierarchy_size,
      `PHI1Paper.TreeCutDecomposition.follows_ultra, `PHI1Paper.TreeCutDecomposition.cell_convex,
      `PHI1Paper.TreeCutDecomposition.cut_decomposition,
      `PHI1Paper.TreeCutDecomposition.slice_cut_decomposition,
      `PHI1Paper.TreeCutDecomposition.follows_thresholdSupported,
      `PHI1Paper.TreeCutDecomposition.follows_supported,
      `PHI1Paper.TreeCutDecomposition.rowFollows_thresholdSupported,
      `PHI1Paper.TreeCellConvexity.no_cross, `PHI1Paper.TreeCellConvexity.topologyCell_convex,
      `PHI1Paper.TreeCellConvexity.topologyCell_cut_decomposition,
      `PHI1Paper.TreeMetricPolytope.slice_subset_metricSlice,
      `PHI1Paper.TreeMetricPolytope.metricSlice_convex,
      `PHI1Paper.TreeMetricPolytope.metricSlice_bounded,
      `PHI1Paper.TreeMetricPolytope.metricSlice_interior]
    true "PHI1Paper.Audits.DeltaTree15"
