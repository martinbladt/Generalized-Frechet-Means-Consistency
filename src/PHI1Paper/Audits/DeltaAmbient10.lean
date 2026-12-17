module

import all PHI1Paper.EightClassification
import all PHI1Paper.EightLifts
import all PHI1Paper.EightNormalization
meta import PHI1ACFree.Audits.Engine

set_option maxHeartbeats 3000000 in
set_option pp.explicit true in
set_option pp.universes true in
set_option pp.fullNames true in
run_cmd do
  PHI1ACFree.Audits.runAudit
    #[`propext, `Quot.sound]
    #[`PHI1Paper.EightClassification, `PHI1Paper.EightLifts, `PHI1Paper.EightNormalization]
    #[`PHI1Paper.CyclicEight.Ambient, `PHI1Paper.CyclicEight.Ambient.model, `PHI1Paper.CyclicEight.Congruent, `PHI1Paper.CyclicEight.Isometry, `PHI1Paper.CyclicEight.Isometry.cells, `PHI1Paper.CyclicEight.Isometry.pairing, `PHI1Paper.CyclicEight.anchor, `PHI1Paper.CyclicEight.anchor_pairs, `PHI1Paper.CyclicEight.anchors, `PHI1Paper.CyclicEight.classification, `PHI1Paper.CyclicEight.fix_mark, `PHI1Paper.CyclicEight.generator, `PHI1Paper.CyclicEight.impossible, `PHI1Paper.CyclicEight.inequivalent, `PHI1Paper.CyclicEight.isometry_of_dot, `PHI1Paper.CyclicEight.lifts, `PHI1Paper.CyclicEight.local_failure, `PHI1Paper.CyclicEight.normal_form, `PHI1Paper.CyclicEight.not_injective, `PHI1Paper.CyclicEight.placed, `PHI1Paper.CyclicEight.retained, `PHI1Paper.CyclicEight.rigid, `PHI1Paper.CyclicEight.shift]
    true "PHI1Paper.Audits.DeltaAmbient10"
