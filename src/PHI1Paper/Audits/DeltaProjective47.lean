module

import all CutLocus47.ProjectiveAmbient
import all CutLocus47.ProjectiveConcrete
import all CutLocus47.ProjectiveMaps
import all CutLocus47.ProjectiveNoChoice
import all CutLocus47.ProjectiveOrder
import all CutLocus47.ProjectiveOscillator
import all CutLocus47.ProjectiveReal
import all CutLocus47.ProjectiveScalar
import all CutLocus47.ProjectiveSymmetry
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`CutLocus47.ProjectiveAmbient, `CutLocus47.ProjectiveConcrete, `CutLocus47.ProjectiveMaps, `CutLocus47.ProjectiveNoChoice, `CutLocus47.ProjectiveOrder, `CutLocus47.ProjectiveOscillator, `CutLocus47.ProjectiveReal, `CutLocus47.ProjectiveScalar, `CutLocus47.ProjectiveSymmetry]
    #[`CutLocus47.ProjectiveNoChoice.Ambient.Geometry, `CutLocus47.ProjectiveNoChoice.Ambient.complex_projective, `CutLocus47.ProjectiveNoChoice.Ambient.projective_spaces, `CutLocus47.ProjectiveNoChoice.Ambient.quaternionic_projective, `CutLocus47.ProjectiveNoChoice.Ambient.real_projective, `CutLocus47.ProjectiveNoChoice.Maps.Laws, `CutLocus47.ProjectiveNoChoice.Maps.exp_iff, `CutLocus47.ProjectiveNoChoice.Maps.exp_log, `CutLocus47.ProjectiveNoChoice.Maps.laws, `CutLocus47.ProjectiveNoChoice.RealModel.complete, `CutLocus47.ProjectiveNoChoice.RealModel.projective_maps, `CutLocus47.ProjectiveNoChoice.RealModel.projective_spaces, `CutLocus47.ProjectiveNoChoice.RealModel.symmetric_spaces, `CutLocus47.ProjectiveNoChoice.RealModel.unions_iff_em, `CutLocus47.ProjectiveNoChoice.Rotation.cut_criteria, `CutLocus47.ProjectiveNoChoice.Rotation.cut_locus, `CutLocus47.ProjectiveNoChoice.Rotation.distance_law, `CutLocus47.ProjectiveNoChoice.Scalar.angular_join, `CutLocus47.ProjectiveNoChoice.Scalar.angular_metric, `CutLocus47.ProjectiveNoChoice.Scalar.intrinsic_eq, `CutLocus47.ProjectiveNoChoice.Scalar.tangent_exp_iff, `CutLocus47.ProjectiveNoChoice.Symmetry.Laws, `CutLocus47.ProjectiveNoChoice.Symmetry.laws, `CutLocus47.ProjectiveNoChoice.Symmetry.noncentral_fixed, `CutLocus47.ProjectiveNoChoice.Symmetry.preserves_distance, `CutLocus47.ProjectiveNoChoice.Symmetry.reverse_exp, `CutLocus47.ProjectiveNoChoice.align, `CutLocus47.ProjectiveNoChoice.horizontalEquiv, `CutLocus47.ProjectiveNoChoice.solution_metric_iff, `CutLocus47.ProjectiveNoChoice.solution_unique, `CutLocus47.ProjectiveNoChoice.tangent_cut_iff, `CutLocus47.ProjectiveNoChoice.totalLE, `CutLocus47.ProjectiveNoChoice.trichotomy]
    true "PHI1Paper.Audits.DeltaProjective47"
