module

import all PHI1Paper.BasisGrowth
import all PHI1Paper.CanonicalMean
import all PHI1Paper.CompactPoint
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.BasisGrowth, `PHI1Paper.CanonicalMean, `PHI1Paper.CompactPoint]
    #[`PhiMeans.ChoiceFree.PHI1.CountableCharts.Basis, `PhiMeans.ChoiceFree.PHI1.CountableCharts.Last, `PhiMeans.ChoiceFree.PHI1.CountableCharts.bounded_indices, `PhiMeans.ChoiceFree.PHI1.CountableCharts.compact_last, `PhiMeans.ChoiceFree.PHI1.CountableCharts.dense_sites, `PhiMeans.ChoiceFree.PHI1.CountableCharts.excluded_open, `PhiMeans.ChoiceFree.PHI1.CountableCharts.growth_from_basis, `PhiMeans.ChoiceFree.PHI1.CountableCharts.hull, `PhiMeans.ChoiceFree.PHI1.CountableCharts.hull_compact, `PhiMeans.ChoiceFree.PHI1.CountableCharts.hull_contains, `PhiMeans.ChoiceFree.PHI1.CountableCharts.last_unique, `PhiMeans.ChoiceFree.PHI1.CountableCharts.shrink, `PhiMeans.ChoiceFree.PHI1.CountableCharts.site_tests, `PhiMeans.ChoiceFree.PHI1.CountableCharts.sites, `PhiMeans.ChoiceFree.PHI1.CountableCharts.stage, `PhiMeans.ChoiceFree.PHI1.CountableCharts.survives, `PhiMeans.ChoiceFree.PHI1.PointModel.Point, `PhiMeans.ChoiceFree.PHI1.PointModel.centered_population_map, `PhiMeans.ChoiceFree.PHI1.PointModel.description_iff, `PhiMeans.ChoiceFree.PHI1.PointModel.evaluate, `PhiMeans.ChoiceFree.PHI1.PointModel.evaluate_point, `PhiMeans.ChoiceFree.PHI1.PointModel.isometry, `PhiMeans.ChoiceFree.PHI1.PointModel.lift, `PhiMeans.ChoiceFree.PHI1.PointModel.metric, `PhiMeans.ChoiceFree.PHI1.PointModel.open_iff, `PhiMeans.ChoiceFree.PHI1.PointModel.ordinary_population_map, `PhiMeans.ChoiceFree.PHI1.PointModel.point, `PhiMeans.ChoiceFree.PHI1.PointModel.point_bijective, `PhiMeans.ChoiceFree.PHI1.PointModel.point_spec, `PhiMeans.ChoiceFree.PHI1.PointModel.realized, `PhiMeans.ChoiceFree.PHI1.PointModel.separation, `PhiMeans.ChoiceFree.PHI1.PointModel.separation_point]
    true "PHI1Paper.Audits.DeltaPoint7"
