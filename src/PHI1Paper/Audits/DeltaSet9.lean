module

import all PHI1Paper.MinimizerContinuity
import all PHI1Paper.SetPopulation
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.MinimizerContinuity, `PHI1Paper.SetPopulation]
    #[`PhiMeans.ChoiceFree.PHI1.Minimizers.centered, `PhiMeans.ChoiceFree.PHI1.Minimizers.continuous, `PhiMeans.ChoiceFree.PHI1.Minimizers.ordinary, `PhiMeans.ChoiceFree.PHI1.SetTarget.El, `PhiMeans.ChoiceFree.PHI1.SetTarget.centered, `PhiMeans.ChoiceFree.PHI1.SetTarget.descriptions, `PhiMeans.ChoiceFree.PHI1.SetTarget.extract, `PhiMeans.ChoiceFree.PHI1.SetTarget.extract_spec, `PhiMeans.ChoiceFree.PHI1.SetTarget.in_set, `PhiMeans.ChoiceFree.PHI1.SetTarget.ordinary, `PhiMeans.ChoiceFree.PHI1.SetTarget.presented, `PhiMeans.ChoiceFree.PHI1.SetTarget.value, `PhiMeans.ChoiceFree.PHI1.SetTarget.value_eq]
    true "PHI1Paper.Audits.DeltaSet9"
