module

import all PHI1Paper.InfinitesimalSymmetry
import all PHI1Paper.ReversalExchange
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.InfinitesimalSymmetry, `PHI1Paper.ReversalExchange]
    #[`PhiMeans.ChoiceFree.PHI1.Hausdorff.Between.map, `PhiMeans.ChoiceFree.PHI1.Hausdorff.PointReflections, `PhiMeans.ChoiceFree.PHI1.Hausdorff.PointReflections.atlas, `PhiMeans.ChoiceFree.PHI1.Hausdorff.PointReflections.swap, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ReversingDerivative, `PhiMeans.ChoiceFree.PHI1.Hausdorff.ReversingDerivative.rays, `PhiMeans.ChoiceFree.PHI1.Hausdorff.chord_unique, `PhiMeans.ChoiceFree.PHI1.Hausdorff.derivative_exchange, `PhiMeans.ChoiceFree.PHI1.Hausdorff.derivative_involution, `PhiMeans.ChoiceFree.PHI1.Hausdorff.derivative_symm, `PhiMeans.ChoiceFree.PHI1.Hausdorff.exact_chord, `PhiMeans.ChoiceFree.PHI1.Hausdorff.inner_step, `PhiMeans.ChoiceFree.PHI1.Hausdorff.transported_lift]
    true "PHI1Paper.Audits.DeltaReflection"
