module

import all PHI1Paper.BallDescent
import all PHI1Paper.BallSequence
import all PHI1Paper.CompleteBalls
import all PHI1Paper.CompleteGeometry
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.BallDescent, `PHI1Paper.BallSequence, `PHI1Paper.CompleteBalls, `PHI1Paper.CompleteGeometry]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.Bad, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.Compact, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.Complete, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.CompleteGraphs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.Eligible, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.First, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.Fits, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.Move, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.bad_walk, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.bisector_of_complete, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.centres, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.converges, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.descend, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.fit_near, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.hopf_rinow, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.hopf_rinow_graphs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.low, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.move_bad, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.move_exists, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.move_unique, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.near_inf, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.of_graphs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.pos, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.progress, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.proper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.proper_graphs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.rad, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.radius_drop, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.same, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.scaledRadius, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.scaledRadius_pos, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.to_graphs, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.travel_bound, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.variation_null, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.variation_null_seq, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.variation_proper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.visited, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Rinow.walk]
    true "PHI1Paper.Audits.DeltaRinow9"
