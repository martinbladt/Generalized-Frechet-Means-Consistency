module

import all PHI1Paper.HomogeneousProper
import all PHI1Paper.LocalContinuation
import all PHI1Paper.LocalHomogeneity
import all PHI1Paper.LocalSymmetricMean
import all PHI1Paper.NormalNeighborhoods
import all PHI1Paper.PatchVolume
import all PHI1Paper.SymmetricNeighborhoods
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.HomogeneousProper, `PHI1Paper.LocalContinuation, `PHI1Paper.LocalHomogeneity, `PHI1Paper.LocalSymmetricMean, `PHI1Paper.NormalNeighborhoods, `PHI1Paper.PatchVolume, `PHI1Paper.SymmetricNeighborhoods]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.EuclideanUpper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.EuclideanUpper.estimate, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Homogeneous, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Moves, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalBall, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalBall.antipode, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalNeighborhoods, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalNeighborhoods.locally_compact, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalNeighborhoods.opposites, `PhiMeans.ChoiceFree.PHI1.Hausdorff.NormalNeighborhoods.patch, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Patch, `PhiMeans.ChoiceFree.PHI1.Hausdorff.Patch.compact_at, `PhiMeans.ChoiceFree.PHI1.Hausdorff.compact_ball_subset, `PhiMeans.ChoiceFree.PHI1.Hausdorff.compact_local_splits, `PhiMeans.ChoiceFree.PHI1.Hausdorff.enlarge_ball, `PhiMeans.ChoiceFree.PHI1.Hausdorff.finite_pieces, `PhiMeans.ChoiceFree.PHI1.Hausdorff.homogeneous_of_reflections, `PhiMeans.ChoiceFree.PHI1.Hausdorff.homogeneous_proper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.inverse_iso, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_hausdorff_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_invariant_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_reflections_of_isolated, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_symmetric_finite, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_symmetric_mean, `PhiMeans.ChoiceFree.PHI1.Hausdorff.local_symmetric_proper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.midpoint_near, `PhiMeans.ChoiceFree.PHI1.Hausdorff.motion, `PhiMeans.ChoiceFree.PHI1.Hausdorff.patch_windows, `PhiMeans.ChoiceFree.PHI1.Hausdorff.pieces, `PhiMeans.ChoiceFree.PHI1.Hausdorff.pieces_cells, `PhiMeans.ChoiceFree.PHI1.Hausdorff.pieces_cover, `PhiMeans.ChoiceFree.PHI1.Hausdorff.pieces_length, `PhiMeans.ChoiceFree.PHI1.Hausdorff.reflection_swaps, `PhiMeans.ChoiceFree.PHI1.Hausdorff.reflection_windows, `PhiMeans.ChoiceFree.PHI1.Hausdorff.reflections_proper, `PhiMeans.ChoiceFree.PHI1.Hausdorff.short_move, `PhiMeans.ChoiceFree.PHI1.Hausdorff.short_nonbranching, `PhiMeans.ChoiceFree.PHI1.Hausdorff.short_reverse, `PhiMeans.ChoiceFree.PHI1.Hausdorff.short_split, `PhiMeans.ChoiceFree.PHI1.Hausdorff.small_closed_ball, `PhiMeans.ChoiceFree.PHI1.Hausdorff.uniform_compact_balls, `PhiMeans.ChoiceFree.PHI1.Hausdorff.volume_invariant]
    true "PHI1Paper.Audits.DeltaLocal7"
