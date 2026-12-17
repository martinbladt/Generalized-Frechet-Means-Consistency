module

import all PHI1Paper.AnnulusCriterion
import all PHI1Paper.AnnulusMass
import all PHI1Paper.BadAnnuli
import all PHI1Paper.EssentialDomination
import all PHI1Paper.LocalAnnuli
import all PHI1Paper.LocalCriterion
import all PHI1Paper.LocalTransfer
import all PHI1Paper.RampGrowth
import all PHI1Paper.RampLoss
import all PHI1Paper.RampTransfer
import all PHI1Paper.ShrinkingSteps
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.AnnulusCriterion, `PHI1Paper.AnnulusMass, `PHI1Paper.BadAnnuli, `PHI1Paper.EssentialDomination, `PHI1Paper.LocalAnnuli, `PHI1Paper.LocalCriterion, `PHI1Paper.LocalTransfer, `PHI1Paper.RampGrowth, `PHI1Paper.RampLoss, `PHI1Paper.RampTransfer, `PHI1Paper.ShrinkingSteps]
    #[`PhiMeans.ChoiceFree.PHI1.Annuli.Bad, `PhiMeans.ChoiceFree.PHI1.Annuli.Charged, `PhiMeans.ChoiceFree.PHI1.Annuli.Converse, `PhiMeans.ChoiceFree.PHI1.Annuli.Flag, `PhiMeans.ChoiceFree.PHI1.Annuli.Hits, `PhiMeans.ChoiceFree.PHI1.Annuli.Least, `PhiMeans.ChoiceFree.PHI1.Annuli.LocalHits, `PhiMeans.ChoiceFree.PHI1.Annuli.LocalTest, `PhiMeans.ChoiceFree.PHI1.Annuli.Spaced, `PhiMeans.ChoiceFree.PHI1.Annuli.Spaced.above, `PhiMeans.ChoiceFree.PHI1.Annuli.Spaced.large, `PhiMeans.ChoiceFree.PHI1.Annuli.Spaced.mon, `PhiMeans.ChoiceFree.PHI1.Annuli.Spaced.nonneg, `PhiMeans.ChoiceFree.PHI1.Annuli.Test, `PhiMeans.ChoiceFree.PHI1.Annuli.Transfer, `PhiMeans.ChoiceFree.PHI1.Annuli.Value, `PhiMeans.ChoiceFree.PHI1.Annuli.admissible, `PhiMeans.ChoiceFree.PHI1.Annuli.admissible_stage, `PhiMeans.ChoiceFree.PHI1.Annuli.append_hinge, `PhiMeans.ChoiceFree.PHI1.Annuli.avoid, `PhiMeans.ChoiceFree.PHI1.Annuli.bad_code, `PhiMeans.ChoiceFree.PHI1.Annuli.band, `PhiMeans.ChoiceFree.PHI1.Annuli.borel, `PhiMeans.ChoiceFree.PHI1.Annuli.charged, `PhiMeans.ChoiceFree.PHI1.Annuli.counterloss, `PhiMeans.ChoiceFree.PHI1.Annuli.criterion, `PhiMeans.ChoiceFree.PHI1.Annuli.dilate, `PhiMeans.ChoiceFree.PHI1.Annuli.doubled, `PhiMeans.ChoiceFree.PHI1.Annuli.essential, `PhiMeans.ChoiceFree.PHI1.Annuli.exceptional_null, `PhiMeans.ChoiceFree.PHI1.Annuli.failure, `PhiMeans.ChoiceFree.PHI1.Annuli.flag, `PhiMeans.ChoiceFree.PHI1.Annuli.flag_no, `PhiMeans.ChoiceFree.PHI1.Annuli.flag_yes, `PhiMeans.ChoiceFree.PHI1.Annuli.gaps, `PhiMeans.ChoiceFree.PHI1.Annuli.hinge_convex, `PhiMeans.ChoiceFree.PHI1.Annuli.inactive, `PhiMeans.ChoiceFree.PHI1.Annuli.indices, `PhiMeans.ChoiceFree.PHI1.Annuli.least_bad, `PhiMeans.ChoiceFree.PHI1.Annuli.local_criterion, `PhiMeans.ChoiceFree.PHI1.Annuli.local_necessary, `PhiMeans.ChoiceFree.PHI1.Annuli.local_sufficient, `PhiMeans.ChoiceFree.PHI1.Annuli.mass_criterion, `PhiMeans.ChoiceFree.PHI1.Annuli.nearby, `PhiMeans.ChoiceFree.PHI1.Annuli.necessary, `PhiMeans.ChoiceFree.PHI1.Annuli.next, `PhiMeans.ChoiceFree.PHI1.Annuli.one, `PhiMeans.ChoiceFree.PHI1.Annuli.outside, `PhiMeans.ChoiceFree.PHI1.Annuli.pick, `PhiMeans.ChoiceFree.PHI1.Annuli.picked, `PhiMeans.ChoiceFree.PHI1.Annuli.points, `PhiMeans.ChoiceFree.PHI1.Annuli.points_spec, `PhiMeans.ChoiceFree.PHI1.Annuli.propagate, `PhiMeans.ChoiceFree.PHI1.Annuli.ramp, `PhiMeans.ChoiceFree.PHI1.Annuli.ramp_at, `PhiMeans.ChoiceFree.PHI1.Annuli.ramp_double, `PhiMeans.ChoiceFree.PHI1.Annuli.room_near, `PhiMeans.ChoiceFree.PHI1.Annuli.seek, `PhiMeans.ChoiceFree.PHI1.Annuli.seek_spec, `PhiMeans.ChoiceFree.PHI1.Annuli.site_spec, `PhiMeans.ChoiceFree.PHI1.Annuli.sites, `PhiMeans.ChoiceFree.PHI1.Annuli.slope, `PhiMeans.ChoiceFree.PHI1.Annuli.slope_pos, `PhiMeans.ChoiceFree.PHI1.Annuli.spaced_sites, `PhiMeans.ChoiceFree.PHI1.Annuli.spike, `PhiMeans.ChoiceFree.PHI1.Annuli.stable, `PhiMeans.ChoiceFree.PHI1.Annuli.stage, `PhiMeans.ChoiceFree.PHI1.Annuli.stage_double, `PhiMeans.ChoiceFree.PHI1.Annuli.step, `PhiMeans.ChoiceFree.PHI1.Annuli.step_pos, `PhiMeans.ChoiceFree.PHI1.Annuli.still_bad, `PhiMeans.ChoiceFree.PHI1.Annuli.sufficient, `PhiMeans.ChoiceFree.PHI1.Annuli.tail_avoid, `PhiMeans.ChoiceFree.PHI1.Annuli.transfer_counterloss, `PhiMeans.ChoiceFree.PHI1.Annuli.two, `PhiMeans.ChoiceFree.PHI1.Annuli.unbounded, `PhiMeans.ChoiceFree.PHI1.Annuli.unique, `PhiMeans.ChoiceFree.PHI1.Annuli.unique_flag]
    true "PHI1Paper.Audits.DeltaAnnuli10"
