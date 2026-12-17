module

import all Lee.ExteriorTopology
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`Lee.ExteriorTopology]
    #[]
    true "PHI1Paper.Audits.DeltaLeeExteriorTopology"
