module

import all Lee.Constructive.ChoiceBoundary
import all Lee.Constructive.CountableCoding
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`Lee.Constructive.ChoiceBoundary, `Lee.Constructive.CountableCoding]
    #[`Lee.Constructive.ChoiceBoundary.exists_fin_witnesses, `Lee.Constructive.CountableCoding.unpair_pair]
    true "PHI1Paper.Audits.DeltaLeeCoding"
