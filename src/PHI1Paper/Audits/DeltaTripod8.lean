module

import all PHI1Paper.TreeArms
import all PHI1Paper.TreeBottleneck
import all PHI1Paper.TreeIntrinsic
import all PHI1Paper.TreeObstruction
import all PHI1Paper.TreePadding
import all PHI1Paper.TreeTripodSteps
import all PHI1Paper.TreeTripods
import all PHI1Paper.TreeWalks
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.TreeArms, `PHI1Paper.TreeBottleneck, `PHI1Paper.TreeIntrinsic, `PHI1Paper.TreeObstruction, `PHI1Paper.TreePadding, `PHI1Paper.TreeTripodSteps, `PHI1Paper.TreeTripods, `PHI1Paper.TreeWalks]
    #[`PHI1Paper.Tripod.A, `PHI1Paper.Tripod.Arm, `PHI1Paper.Tripod.B, `PHI1Paper.Tripod.D, `PHI1Paper.Tripod.HasTripod, `PHI1Paper.Tripod.O, `PHI1Paper.Tripod.Pairing, `PHI1Paper.Tripod.Preserves, `PHI1Paper.Tripod.Reachable, `PHI1Paper.Tripod.Separated, `PHI1Paper.Tripod.Straddles, `PHI1Paper.Tripod.Ultra, `PHI1Paper.Tripod.Walk, `PHI1Paper.Tripod.across, `PHI1Paper.Tripod.all_tripods, `PHI1Paper.Tripod.arm_box, `PHI1Paper.Tripod.arm_center, `PHI1Paper.Tripod.arm_length, `PHI1Paper.Tripod.arm_mix, `PHI1Paper.Tripod.arm_sq, `PHI1Paper.Tripod.arm_sum, `PHI1Paper.Tripod.atHeight, `PHI1Paper.Tripod.attach, `PHI1Paper.Tripod.attach_box, `PHI1Paper.Tripod.attach_chord, `PHI1Paper.Tripod.attach_mix, `PHI1Paper.Tripod.attach_sum, `PHI1Paper.Tripod.below, `PHI1Paper.Tripod.below_bounded, `PHI1Paper.Tripod.bottleneck, `PHI1Paper.Tripod.box, `PHI1Paper.Tripod.cases3, `PHI1Paper.Tripod.chord_lower, `PHI1Paper.Tripod.chord_sym, `PHI1Paper.Tripod.chord_tri, `PHI1Paper.Tripod.cone, `PHI1Paper.Tripod.coneIntrinsic, `PHI1Paper.Tripod.cone_reachable, `PHI1Paper.Tripod.cone_tripod, `PHI1Paper.Tripod.endpoint, `PHI1Paper.Tripod.extra, `PHI1Paper.Tripod.fsconst, `PHI1Paper.Tripod.gate, `PHI1Paper.Tripod.gate_tie, `PHI1Paper.Tripod.hub, `PHI1Paper.Tripod.impossible, `PHI1Paper.Tripod.infLength, `PHI1Paper.Tripod.intrinsic, `PHI1Paper.Tripod.leaf, `PHI1Paper.Tripod.left_sub, `PHI1Paper.Tripod.length_glb, `PHI1Paper.Tripod.meets_star, `PHI1Paper.Tripod.mix, `PHI1Paper.Tripod.mix_dist, `PHI1Paper.Tripod.mix_mass, `PHI1Paper.Tripod.mix_star, `PHI1Paper.Tripod.no_intrinsic_cone, `PHI1Paper.Tripod.no_intrinsic_projective, `PHI1Paper.Tripod.norm_mass, `PHI1Paper.Tripod.normalizedSet, `PHI1Paper.Tripod.normalized_eq, `PHI1Paper.Tripod.obstruction_identity, `PHI1Paper.Tripod.pad, `PHI1Paper.Tripod.pad_box, `PHI1Paper.Tripod.pad_chord, `PHI1Paper.Tripod.pad_mix, `PHI1Paper.Tripod.pad_sum, `PHI1Paper.Tripod.padded_arm, `PHI1Paper.Tripod.padded_center, `PHI1Paper.Tripod.padded_segment, `PHI1Paper.Tripod.projectiveIntrinsic, `PHI1Paper.Tripod.projective_tripod, `PHI1Paper.Tripod.radius, `PHI1Paper.Tripod.radius_pos, `PHI1Paper.Tripod.radius_sq, `PHI1Paper.Tripod.right_add, `PHI1Paper.Tripod.right_sub, `PHI1Paper.Tripod.same, `PHI1Paper.Tripod.scalar_cross, `PHI1Paper.Tripod.scalar_zero, `PHI1Paper.Tripod.segment, `PHI1Paper.Tripod.sep_AB, `PHI1Paper.Tripod.sep_AD, `PHI1Paper.Tripod.sep_BD, `PHI1Paper.Tripod.slice, `PHI1Paper.Tripod.slice_reachable, `PHI1Paper.Tripod.small_le, `PHI1Paper.Tripod.split_sign, `PHI1Paper.Tripod.spoke, `PHI1Paper.Tripod.star_lower, `PHI1Paper.Tripod.step_norm, `PHI1Paper.Tripod.step_pos, `PHI1Paper.Tripod.straight_dist, `PHI1Paper.Tripod.tailM, `PHI1Paper.Tripod.tail_reduces, `PHI1Paper.Tripod.three, `PHI1Paper.Tripod.tie, `PHI1Paper.Tripod.tie_eq, `PHI1Paper.Tripod.tree_tripod, `PHI1Paper.Tripod.tri_box, `PHI1Paper.Tripod.tri_sq, `PHI1Paper.Tripod.tri_sum, `PHI1Paper.Tripod.trim, `PHI1Paper.Tripod.trim_bound, `PHI1Paper.Tripod.trim_pad, `PHI1Paper.Tripod.trim_ultra, `PHI1Paper.Tripod.unitStep, `PHI1Paper.Tripod.walk_bound]
    true "PHI1Paper.Audits.DeltaTripod8"
