module

import all CutLocus.ProjectiveNoChoice
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`CutLocus.ProjectiveNoChoice]
    #[`CutLocus.ProjectiveNoChoice.exp_cut_iff, `CutLocus.ProjectiveNoChoice.multiple_short_iff, `CutLocus.ProjectiveNoChoice.orthogonal_product_iff, `CutLocus.ProjectiveNoChoice.solution_metric_iff, `CutLocus.ProjectiveNoChoice.tangent_cut_iff]
    true "PHI1Paper.Audits.DeltaCutGeometry"
