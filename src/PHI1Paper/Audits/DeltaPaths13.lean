module

import all PHI1Paper.OpenCalculus
import all PHI1Paper.OpenLength
import all PHI1Paper.OpenSpeed
import all PHI1Paper.RawPath
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.OpenCalculus, `PHI1Paper.OpenLength, `PHI1Paper.OpenSpeed, `PHI1Paper.RawPath]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Atlas.approximate, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Atlas.by_arcs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Atlas.distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Atlas.local_bound, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.ByArcs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.ByArcs.unique, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.COne, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.COne.affine, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.COne.inverse, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.COne.locations, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.COne.of_arc, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.ContinuousScalar, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Differentiates, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Length, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.Length.lower, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.LocalBound, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.LocalExpression, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.LocalExpression.cont, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.LocalExpression.lip, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.TwiceDifferentiable, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.TwiceDifferentiable.regular, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.along, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.arc_integral, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.compatible_distance, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.distance_abs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.expression, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.forget, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.local_to_global, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.same_data, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.strict_interval, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.uniform_speed, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.upper_cost, `PhiMeans.ChoiceFree.PHI1.Hausdorff.AtlasConstruction.within_interval]
    true "PHI1Paper.Audits.DeltaPaths13"
