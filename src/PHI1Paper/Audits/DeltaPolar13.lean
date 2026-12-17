module

import all PHI1Paper.PolarBounded
import all PHI1Paper.PolarProbability
import all PHI1Paper.PolarWeight
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.PolarBounded, `PHI1Paper.PolarProbability, `PHI1Paper.PolarWeight]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.counterexample_of_area, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.density_exists, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.density_unique, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.dominated_series, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.enlarge, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.eventIntegral, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.event_add, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.event_bounds, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.event_law, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.finite_restriction, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.merge, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.normalized_law, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.normalizing_equation, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.restriction_add, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Polar.total_weight]
    true "PHI1Paper.Audits.DeltaPolar13"
