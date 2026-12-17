module

import all PHI1Paper.ChartDensity
import all PHI1Paper.MetricDifferential
import all PHI1Paper.NormalProperness
import all PHI1Paper.SegmentBisector
import all PHI1Paper.ShortSplitting
import all PhiMeans.Geometry.ChoiceFreeCutRadialBisector28
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.ChartDensity, `PHI1Paper.MetricDifferential, `PHI1Paper.NormalProperness, `PHI1Paper.SegmentBisector, `PHI1Paper.ShortSplitting, `PhiMeans.Geometry.ChoiceFreeCutRadialBisector28]
    #[`PhiMeans.ChoiceFree.CutEuclidean.HasUniqueBackwardExtension28, `PhiMeans.ChoiceFree.CutEuclidean.partialGraph_modulus_of_compactSeparatedPairs28, `PhiMeans.ChoiceFree.CutEuclidean.radialBisector_unique28, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ChartCover, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ChartCover.dense, `PhiMeans.ChoiceFree.PHI1.Hausdorff.DifferentialSymmetry, `PhiMeans.ChoiceFree.PHI1.Hausdorff.DifferentialSymmetry.exchange, `PhiMeans.ChoiceFree.PHI1.Hausdorff.DifferentialSymmetry.reflections, `PhiMeans.ChoiceFree.PHI1.Hausdorff.LocalSplitting, `PhiMeans.ChoiceFree.PHI1.Hausdorff.MetricDifferential, `PhiMeans.ChoiceFree.PHI1.Hausdorff.MetricDifferential.reverse, `PhiMeans.ChoiceFree.PHI1.Hausdorff.MetricDifferential.upper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.MinusIdentity, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalData.compact_ball, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalData.compact_image, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalData.cover, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalData.reach_local, `PhiMeans.ChoiceFree.PHI1.Hausdorff.advance_local, `PhiMeans.ChoiceFree.PHI1.Hausdorff.atlas_backward_extension, `PhiMeans.ChoiceFree.PHI1.Hausdorff.atlas_growth, `PhiMeans.ChoiceFree.PHI1.Hausdorff.bisector_single_intersection, `PhiMeans.ChoiceFree.PHI1.Hausdorff.chartSequence, `PhiMeans.ChoiceFree.PHI1.Hausdorff.growth_of_charts, `PhiMeans.ChoiceFree.PHI1.Hausdorff.growth_of_normal_atlas, `PhiMeans.ChoiceFree.PHI1.Hausdorff.intrinsic_bisector, `PhiMeans.ChoiceFree.PHI1.Hausdorff.intrinsic_symm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_splitting, `PhiMeans.ChoiceFree.PHI1.Hausdorff.proper_of_atlas, `PhiMeans.ChoiceFree.PHI1.Hausdorff.rationalVector, `PhiMeans.ChoiceFree.PHI1.Hausdorff.rationalVector_dense]
    true "PHI1Paper.Audits.DeltaCoordinates"
