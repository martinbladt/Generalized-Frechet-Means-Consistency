module

import all PHI1Paper.NormalRay
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.NormalRay]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.atlas_rational_ray, `PhiMeans.ChoiceFree.PHI1.Hausdorff.atlas_ray, `PhiMeans.ChoiceFree.PHI1.Hausdorff.long_direction, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ray_direction, `PhiMeans.ChoiceFree.PHI1.Hausdorff.scaled_closed]
    true "PHI1Paper.Audits.DeltaRay"
