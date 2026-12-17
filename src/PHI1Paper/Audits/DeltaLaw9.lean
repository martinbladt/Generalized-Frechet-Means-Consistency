module

import all PHI1Paper.EventPortion
import all PHI1Paper.OpenDomination
import all PHI1Paper.RadialSupportGrowth
import all PHI1Paper.SpreadTests
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.EventPortion, `PHI1Paper.OpenDomination, `PHI1Paper.RadialSupportGrowth, `PHI1Paper.SpreadTests]
    #[`PhiMeans.ChoiceFree.PHI1.Spread.BoundOn, `PhiMeans.ChoiceFree.PHI1.Spread.Charges, `PhiMeans.ChoiceFree.PHI1.Spread.RadialNet, `PhiMeans.ChoiceFree.PHI1.Spread.Room, `PhiMeans.ChoiceFree.PHI1.Spread.aggregate, `PhiMeans.ChoiceFree.PHI1.Spread.budgetPos, `PhiMeans.ChoiceFree.PHI1.Spread.ceiling, `PhiMeans.ChoiceFree.PHI1.Spread.centers, `PhiMeans.ChoiceFree.PHI1.Spread.divided, `PhiMeans.ChoiceFree.PHI1.Spread.domination, `PhiMeans.ChoiceFree.PHI1.Spread.event_test, `PhiMeans.ChoiceFree.PHI1.Spread.exceptional, `PhiMeans.ChoiceFree.PHI1.Spread.exceptional_open, `PhiMeans.ChoiceFree.PHI1.Spread.exceptional_sequence, `PhiMeans.ChoiceFree.PHI1.Spread.factor, `PhiMeans.ChoiceFree.PHI1.Spread.factor_nonneg, `PhiMeans.ChoiceFree.PHI1.Spread.growth, `PhiMeans.ChoiceFree.PHI1.Spread.growth_from_full_support, `PhiMeans.ChoiceFree.PHI1.Spread.growth_from_radial_support, `PhiMeans.ChoiceFree.PHI1.Spread.loss_scalar, `PhiMeans.ChoiceFree.PHI1.Spread.numeral, `PhiMeans.ChoiceFree.PHI1.Spread.numeral_nonneg, `PhiMeans.ChoiceFree.PHI1.Spread.portion, `PhiMeans.ChoiceFree.PHI1.Spread.portion_bound, `PhiMeans.ChoiceFree.PHI1.Spread.portion_exact, `PhiMeans.ChoiceFree.PHI1.Spread.portion_zero, `PhiMeans.ChoiceFree.PHI1.Spread.scale_sum, `PhiMeans.ChoiceFree.PHI1.Spread.support_charges]
    true "PHI1Paper.Audits.DeltaLaw9"
