module

import all PHI1Paper.GroupExchange
import all PHI1Paper.PositiveExchange
import all PHI1Paper.PositiveMesh
import all PHI1Paper.ProjectiveDistance
import all PHI1Paper.ProjectiveMeans
import all PHI1Paper.ProjectiveMirror
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.GroupExchange, `PHI1Paper.PositiveExchange, `PHI1Paper.PositiveMesh, `PHI1Paper.ProjectiveDistance, `PHI1Paper.ProjectiveMeans, `PHI1Paper.ProjectiveMirror]
    #[`PHI1Paper.ProjectiveExchange.Space, `PHI1Paper.ProjectiveExchange.consequence, `PHI1Paper.ProjectiveExchange.laws, `PHI1Paper.ProjectiveExchange.metric, `PHI1Paper.ProjectiveExchange.midpoint_mirror, `PHI1Paper.ProjectiveExchange.projective_means, `PHI1Paper.ProjectiveExchange.reflect_row, `PHI1Paper.ProjectiveExchange.swaps, `PHI1Paper.ProjectiveExchange.twice_turn, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.invariant_group_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.product_exchange, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.product_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Germ.transvection_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.center, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.cover_null, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.finite_piece, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.full, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.positive_patch, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.symm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.thicken, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Mass.thicken_open]
    true "PHI1Paper.Audits.DeltaExchange10"
